import PanZk.Bushel.ClassKit

/-!
# `PanZk.Layerless.ChainWords` — exact arithmetic on words for a class's bound words

A program of the class kit binds words before its guards (`Kit.PArm.lets`): bound word `j` is the
value of its expression in the environment with the words before it. This file writes those
bound words as a small program (`M`: from the slot of its first word, the expressions it binds and
its result), and proves what each piece computes once, for every environment, by its effect on
the final environment `E` (`Sat`: every bound slot of `E` holds its expression's value in `E`).

`bound_sat`: binding well-scoped words in an environment gives such an `E`, which keeps the
environment as its prefix. `Holds E m Q`: whenever `E` satisfies the words `m` binds, its result
meets `Q`; it composes along `do` (`Holds.bind'`, `Holds.emit_bind`).

The pieces, each with its exact statement over the numbers the words stand for:

* `mulN n m f`: the product of `f` by the low `n` bits of `m`, by shift and add (the cycle's step
  programs have no multiply rows); `mulWide n`: a word by an `n`-bit word (`n ≤ 32`), two words;
  `mulWW`: two words, two words; `rowW`, `rowN n`: several words by a word or by an `n`-bit
  word; `mulL2`: several words by two.
* `addL`: words plus words with a carry chain.
* `eqL`, `ltL`, `leL`: comparisons of numbers of several words.
* `sel`: a select by a bit.
* `shrB`, `shlB`, `shr2B`: shifts by a variable amount, one constant shift per bit.
* `divBit`: the bit of `q * D ≤ N < q * D + D`, which holds exactly of `q = N / D`
  (`quot_iff`): a quotient the caller supplies and the program checks.

Numbers of several words are little-endian (`valL`). No statement is a check of values: each is
proved for all words.
-/

namespace PanZk.Layerless.ChainWords

open PanZk.Bushel
open PanZk.Bushel.Kit (W)
open PanZk.Pancake (boolWord wordCmp)

set_option autoImplicit false

/-! ## Bound words -/

/-- A program that binds words: from the slot of its first bound word, the expressions it binds
in order and its result. -/
def M (α : Type) : Type := Nat → List BExp × α

namespace M

def pure' {α : Type} (a : α) : M α := fun _ => ([], a)

def bind' {α β : Type} (m : M α) (f : α → M β) : M β := fun o =>
  let r := m o
  let r' := f r.2 (o + r.1.length)
  (r.1 ++ r'.1, r'.2)

instance : Monad M where
  pure := pure'
  bind := bind'

end M

/-- Bind one word; its result is the slot it takes. -/
def emit (x : BExp) : M BExp := fun o => ([x], .var o)

/-- The bound words of `m` from slot `o`. -/
def M.lets {α : Type} (m : M α) (o : Nat) : List BExp := (m o).1

/-- The result of `m` from slot `o`. -/
def M.out {α : Type} (m : M α) (o : Nat) : α := (m o).2

/-- `E` holds, at slots `o, o + 1, ..`, the values in `E` of the expressions `l`. -/
def Sat (E : List W) : Nat → List BExp → Prop
  | _, [] => True
  | o, x :: r => E.getD o 0 = x.eval E ∧ Sat E (o + 1) r

theorem sat_append (E : List W) :
    ∀ (o : Nat) (l₁ l₂ : List BExp), Sat E o (l₁ ++ l₂) ↔ Sat E o l₁ ∧ Sat E (o + l₁.length) l₂
  | o, [], l₂ => by simp [Sat]
  | o, x :: r, l₂ => by
    simp only [List.cons_append, Sat, sat_append E (o + 1) r l₂, List.length_cons, and_assoc]
    rw [show o + 1 + r.length = o + (r.length + 1) by omega]

/-- Whenever `E` satisfies the words `m` binds, from any slot, its result meets `Q`. -/
def Holds {α : Type} (E : List W) (m : M α) (Q : α → Prop) : Prop :=
  ∀ o, Sat E o (m o).1 → Q (m o).2

namespace Holds

variable {E : List W}

theorem pure_ {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Holds E (pure a : M α) Q :=
  fun _ _ => h

theorem bind_ {α β : Type} {m : M α} {f : α → M β} {P : α → Prop} {Q : β → Prop}
    (hm : Holds E m P) (hf : ∀ a, P a → Holds E (f a) Q) : Holds E (m >>= f) Q := by
  intro o h
  have h' : Sat E o ((m o).1 ++ (f (m o).2 (o + (m o).1.length)).1) := h
  rw [sat_append] at h'
  exact hf _ (hm o h'.1) _ h'.2

theorem emit_ (x : BExp) : Holds E (emit x) fun v => v.eval E = x.eval E :=
  fun _ h => h.1

theorem emit_bind {β : Type} {x : BExp} {f : BExp → M β} {Q : β → Prop}
    (hf : ∀ v, v.eval E = x.eval E → Holds E (f v) Q) : Holds E (emit x >>= f) Q :=
  bind_ (emit_ x) hf

theorem mono {α : Type} {m : M α} {P Q : α → Prop} (h : Holds E m P) (pq : ∀ a, P a → Q a) :
    Holds E m Q :=
  fun o s => pq _ (h o s)

end Holds

/-- Every bound word reads only slots before its own. -/
def Scoped : Nat → List BExp → Bool
  | _, [] => true
  | d, x :: r => x.wf d && Scoped (d + 1) r

private theorem getD_append_left (e t : List W) (i : Nat) (h : i < e.length) :
    (e ++ t).getD i 0 = e.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Binding keeps the environment as a prefix. -/
theorem bound_prefix : ∀ (ls : List BExp) (e : List W), ∃ t, Kit.bound ls e = e ++ t
  | [], e => ⟨[], by simp [Kit.bound]⟩
  | x :: r, e => by
    obtain ⟨t, ht⟩ := bound_prefix r (e ++ [x.eval e])
    exact ⟨[x.eval e] ++ t, by simp [Kit.bound, ht]⟩

/-- **Binding well-scoped words gives an environment that satisfies them.** -/
theorem bound_sat : ∀ (ls : List BExp) (e : List W), Scoped e.length ls = true →
    Sat (Kit.bound ls e) e.length ls
  | [], _, _ => trivial
  | x :: r, e, h => by
    simp only [Scoped, Bool.and_eq_true] at h
    have ih := bound_sat r (e ++ [x.eval e]) (by simpa using h.2)
    obtain ⟨t, ht⟩ := bound_prefix r (e ++ [x.eval e])
    refine ⟨?_, ?_⟩
    · show (Kit.bound r (e ++ [x.eval e])).getD e.length 0 = x.eval (Kit.bound r (e ++ [x.eval e]))
      rw [ht, List.append_assoc, BExp.eval_append x e.length e _ h.1 rfl]
      simp [List.getD_eq_getElem?_getD]
    · have ih' := ih
      simp only [List.length_append, List.length_singleton] at ih'
      exact ih'

/-- The environment's own slots are unchanged by binding. -/
theorem bound_getD (ls : List BExp) (e : List W) (i : Nat) (h : i < e.length) :
    (Kit.bound ls e).getD i 0 = e.getD i 0 := by
  obtain ⟨t, ht⟩ := bound_prefix ls e
  rw [ht, getD_append_left _ _ _ h]

/-! ## Values -/

/-- The number a word expression stands for in `E`. -/
def nv (E : List W) (x : BExp) : Nat := (x.eval E).toNat

theorem nv_lt (E : List W) (x : BExp) : nv E x < 2 ^ 64 := (x.eval E).isLt

/-- The number of several words, little-endian. -/
def valL (E : List W) : List BExp → Nat
  | [] => 0
  | x :: r => nv E x + 2 ^ 64 * valL E r

theorem valL_lt (E : List W) : ∀ l : List BExp, valL E l < 2 ^ (64 * l.length)
  | [] => by simp [valL]
  | x :: r => by
    have h1 := nv_lt E x
    have h2 := valL_lt E r
    simp only [valL, List.length_cons]
    rw [show 64 * (r.length + 1) = 64 + 64 * r.length by grind, Nat.pow_add]
    have : 2 ^ 64 * valL E r + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * r.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem valL_append (E : List W) :
    ∀ l₁ l₂ : List BExp, valL E (l₁ ++ l₂) = valL E l₁ + 2 ^ (64 * l₁.length) * valL E l₂
  | [], l₂ => by simp [valL]
  | x :: r, l₂ => by
    simp only [List.cons_append, valL, valL_append E r l₂, List.length_cons]
    rw [show 64 * (r.length + 1) = 64 + 64 * r.length by grind, Nat.pow_add]
    grind

/-- `n` zero words. -/
def zeros (n : Nat) : List BExp := List.replicate n (.lit 0)

theorem valL_zeros (E : List W) : ∀ n : Nat, valL E (zeros n) = 0
  | 0 => rfl
  | n + 1 => by
    show nv E (.lit 0) + 2 ^ 64 * valL E (zeros n) = 0
    rw [valL_zeros E n]
    rfl

/-- `l` padded with zero words to `n` words. -/
def pad (n : Nat) (l : List BExp) : List BExp := l ++ zeros (n - l.length)

theorem valL_pad (E : List W) (n : Nat) (l : List BExp) : valL E (pad n l) = valL E l := by
  simp [pad, valL_append, valL_zeros]

theorem pad_length (n : Nat) (l : List BExp) (h : l.length ≤ n) : (pad n l).length = n := by
  simp [pad, zeros]; omega

/-! ## Evaluation -/

section Eval

variable (E : List W)

@[simp] theorem ev_var (i : Nat) : (BExp.var i).eval E = E.getD i 0 := rfl
@[simp] theorem ev_const (w : W) : (BExp.const w).eval E = w := rfl
@[simp] theorem ev_add (a b : BExp) : (BExp.op .Add a b).eval E = a.eval E + b.eval E := rfl
@[simp] theorem ev_sub (a b : BExp) : (BExp.op .Sub a b).eval E = a.eval E - b.eval E := rfl
@[simp] theorem ev_and (a b : BExp) : (BExp.op .And a b).eval E = a.eval E &&& b.eval E := rfl
@[simp] theorem ev_or (a b : BExp) : (BExp.op .Or a b).eval E = a.eval E ||| b.eval E := rfl
@[simp] theorem ev_xor (a b : BExp) : (BExp.op .Xor a b).eval E = a.eval E ^^^ b.eval E := rfl
@[simp] theorem ev_shl (a : BExp) (n : Nat) : (BExp.shift .Lsl a n).eval E = a.eval E <<< n := rfl
@[simp] theorem ev_shr (a : BExp) (n : Nat) : (BExp.shift .Lsr a n).eval E = a.eval E >>> n := rfl
@[simp] theorem ev_cmp (c : PanZk.Pancake.Cmp) (a b : BExp) :
    (BExp.cmp c a b).eval E = boolWord (wordCmp c (a.eval E) (b.eval E)) := rfl

theorem nv_var (i : Nat) : nv E (.var i) = (E.getD i 0).toNat := rfl

theorem nv_lit (n : Nat) (h : n < 2 ^ 64) : nv E (.lit n) = n := by
  simp [nv, BExp.lit, Nat.mod_eq_of_lt h]

theorem nv_add (a b : BExp) : nv E (.op .Add a b) = (nv E a + nv E b) % 2 ^ 64 := by
  simp [nv, BitVec.toNat_add]

theorem nv_sub (a b : BExp) : nv E (.op .Sub a b) = (2 ^ 64 - nv E b + nv E a) % 2 ^ 64 := by
  simp [nv, BitVec.toNat_sub]

theorem nv_shr (a : BExp) (n : Nat) : nv E (.shift .Lsr a n) = nv E a / 2 ^ n := by
  simp [nv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem nv_shl (a : BExp) (n : Nat) : nv E (.shift .Lsl a n) = nv E a * 2 ^ n % 2 ^ 64 := by
  simp [nv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem nv_mask (a : BExp) (k : Nat) (hk : k ≤ 64) :
    nv E (.op .And a (.lit (2 ^ k - 1))) = nv E a % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have := Nat.one_le_two_pow (n := k)
    omega
  simp only [nv, ev_and, BitVec.toNat_and, BExp.lit, ev_const, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

end Eval

/-! ## Bits -/

theorem ifT {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ifF {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem boolWord_toNat (β : Bool) : (boolWord β).toNat = if β then 1 else 0 := by
  cases β <;> rfl

theorem boolWord_le (β : Bool) : (boolWord β).toNat ≤ 1 := by
  cases β <;> decide

theorem and_bits (β γ : Bool) : boolWord β &&& boolWord γ = boolWord (β && γ) := by
  cases β <;> cases γ <;> rfl

theorem or_bits (β γ : Bool) : boolWord β ||| boolWord γ = boolWord (β || γ) := by
  cases β <;> cases γ <;> rfl

theorem not_bit (β : Bool) : boolWord β ^^^ 1#64 = boolWord !β := by
  cases β <;> rfl

theorem cmp_lower (a b : W) : boolWord (wordCmp .Lower a b) = boolWord (decide (a.toNat < b.toNat)) :=
  rfl

theorem cmp_equal (a b : W) : boolWord (wordCmp .Equal a b) = boolWord (decide (a.toNat = b.toNat)) := by
  have e : (a == b) = decide (a.toNat = b.toNat) := by
    by_cases h : a = b
    · subst h; simp
    · have h' : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      simp [h, h']
  simp only [wordCmp, e]

theorem decide_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
  decide_eq_decide.mpr h

theorem nv_bit (E : List W) (x : BExp) (β : Bool) (h : x.eval E = boolWord β) :
    nv E x = if β then 1 else 0 := by
  unfold nv; rw [h]; cases β <;> rfl

theorem nv_lower (E : List W) (a b : BExp) :
    nv E (.cmp .Lower a b) = if nv E a < nv E b then 1 else 0 := by
  rw [nv_bit E _ (decide (nv E a < nv E b)) rfl]
  by_cases h : nv E a < nv E b <;> simp [h]

/-- The select of `a` or `b` by a bit `c`. -/
def sel (c a b : BExp) : BExp := .xor b (.and (.xor a b) (.sub (.lit 0) c))

theorem sel_eval (E : List W) (c a b : BExp) (β : Bool) (h : c.eval E = boolWord β) :
    (sel c a b).eval E = if β then a.eval E else b.eval E := by
  simp only [sel, ev_xor, ev_and, ev_sub, h]
  cases β
  · show _ ^^^ ((_ ^^^ _) &&& (0#64 - 0#64)) = _
    simp
  · show b.eval E ^^^ ((a.eval E ^^^ b.eval E) &&& (0#64 - 1#64)) = a.eval E
    have m1 : (0#64 : W) - 1#64 = BitVec.allOnes 64 := by decide
    rw [m1, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_comm (b.eval E), BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero]

theorem nv_sel (E : List W) (c a b : BExp) (β : Bool) (h : c.eval E = boolWord β) :
    nv E (sel c a b) = if β then nv E a else nv E b := by
  unfold nv; rw [sel_eval E c a b β h]; cases β <;> rfl

/-! ## Products -/

/-- The product of `f` by bits `off .. off + n - 1` of `m`, by shift and add. -/
def mulNo (off n : Nat) (m f : BExp) : BExp :=
  (List.range n).foldl
    (fun acc i => .add acc (.and (.sub (.lit 0) (.and (.shr m (off + i)) (.lit 1))) (.shl f i)))
    (.lit 0)

/-- The product of `f` by the low `n` bits of `m`. -/
def mulN (n : Nat) (m f : BExp) : BExp := mulNo 0 n m f

private theorem mulN_term (m f : W) (i : Nat) :
    (0 - ((m >>> i) &&& 1)) &&& (f <<< i) =
      BitVec.ofNat 64 (m.toNat / 2 ^ i % 2 * 2 ^ i * f.toNat) := by
  have bit : (m >>> i) &&& 1 = BitVec.ofNat 64 (m.toNat / 2 ^ i % 2) := by
    apply BitVec.eq_of_toNat_eq
    have lt : m.toNat / 2 ^ i % 2 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact Nat.and_one_is_mod _
  rw [bit]
  rcases Nat.mod_two_eq_zero_or_one (m.toNat / 2 ^ i) with z | o
  · rw [z]
    simp
  · rw [o]
    have ones : (0 : W) - BitVec.ofNat 64 1 = BitVec.allOnes 64 := by decide
    rw [ones, BitVec.allOnes_and, Nat.one_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    rw [Nat.mul_comm]

private theorem shr_shr (m : W) (a b : Nat) : m >>> (a + b) = (m >>> a) >>> b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add,
    Nat.div_div_eq_div_mul]

private theorem mulN_fold (E : List W) (off : Nat) (m f : BExp) :
    ∀ (l : List Nat) (acc : BExp),
      ((l.foldl (fun acc i => BExp.add acc
          (.and (.sub (.lit 0) (.and (.shr m (off + i)) (.lit 1))) (.shl f i))) acc).eval E) =
        l.foldl (fun (acc : W) i => acc +
          ((0 - (((m.eval E >>> off) >>> i) &&& 1)) &&& (f.eval E <<< i))) (acc.eval E)
  | [], _ => rfl
  | i :: l, acc => by
    simp only [List.foldl]
    rw [mulN_fold E off m f l]
    simp only [ev_add, ev_and, ev_sub, ev_shr, ev_shl, BExp.lit, ev_const, shr_shr]
    rfl

private theorem mulN_partial (m f : W) (n : Nat) :
    (List.range n).foldl (fun (acc : W) (i : Nat) => acc + ((0 - ((m >>> i) &&& 1)) &&& (f <<< i))) 0 =
      BitVec.ofNat 64 (m.toNat % 2 ^ n * f.toNat) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl]
    rw [mulN_term, ← BitVec.ofNat_add]
    congr 1
    rw [Nat.mod_pow_succ, Nat.add_mul, Nat.mul_comm (2 ^ n)]

theorem mulNo_eval (E : List W) (off n : Nat) (m f : BExp) :
    (mulNo off n m f).eval E =
      BitVec.ofNat 64 ((m.eval E).toNat / 2 ^ off % 2 ^ n * (f.eval E).toNat) := by
  unfold mulNo
  rw [mulN_fold]
  have := mulN_partial (m.eval E >>> off) (f.eval E) n
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  exact this

theorem mulN_eval (E : List W) (n : Nat) (m f : BExp) :
    (mulN n m f).eval E = BitVec.ofNat 64 ((m.eval E).toNat % 2 ^ n * (f.eval E).toNat) := by
  rw [mulN, mulNo_eval]; simp

/-- **The shift-and-add product is the product** of `f` by an `m` below `2 ^ n`, when it fits a
word. -/
theorem nv_mulN (E : List W) (n : Nat) (m f : BExp) (hm : nv E m < 2 ^ n)
    (hp : nv E m * nv E f < 2 ^ 64) : nv E (mulN n m f) = nv E m * nv E f := by
  unfold nv at *
  rw [mulN_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hp]

theorem nv_eq (E : List W) {v x : BExp} (h : v.eval E = x.eval E) : nv E v = nv E x := by
  unfold nv; rw [h]

/-- The low and high words of a word `f` times bits `off .. off + n - 1` of `m` (`n ≤ 32`): two
products of `n` terms each. -/
def mulWide (off n : Nat) (m f : BExp) : M (BExp × BExp) := do
  let hp ← emit (mulNo off n m (.shr f 32))
  let lp ← emit (mulNo off n m (.and f (.lit (2 ^ 32 - 1))))
  let lo ← emit (.add (.shl hp 32) lp)
  let hi ← emit (.add (.shr hp 32) (.cmp .Lower lo lp))
  pure (lo, hi)

theorem mulWide_spec (E : List W) (off n : Nat) (m f : BExp) (hn : n ≤ 32) :
    Holds E (mulWide off n m f) fun r =>
      nv E r.1 + 2 ^ 64 * nv E r.2 = nv E m / 2 ^ off % 2 ^ n * nv E f ∧ nv E r.2 < 2 ^ 32 := by
  refine Holds.emit_bind fun hp hhp => Holds.emit_bind fun lp hlp =>
    Holds.emit_bind fun lo hlo => Holds.emit_bind fun hi hhi => Holds.pure_ ?_
  have hμ : nv E m / 2 ^ off % 2 ^ n < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) hn)
  generalize hμe : nv E m / 2 ^ off % 2 ^ n = μ at hμ
  have hf := nv_lt E f
  have php : μ * (nv E f / 2 ^ 32) < 2 ^ 64 := by
    calc μ * (nv E f / 2 ^ 32) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hμ (by omega)
      _ = 2 ^ 64 := by decide
  have plp : μ * (nv E f % 2 ^ 32) < 2 ^ 64 := by
    calc μ * (nv E f % 2 ^ 32) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hμ (by omega)
      _ = 2 ^ 64 := by decide
  have ehp : nv E hp = μ * (nv E f / 2 ^ 32) := by
    rw [nv_eq E hhp]; unfold nv
    rw [mulNo_eval, BitVec.toNat_ofNat]
    simp only [ev_shr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold nv at hμe php; rw [hμe, Nat.mod_eq_of_lt php]
  have elp : nv E lp = μ * (nv E f % 2 ^ 32) := by
    rw [nv_eq E hlp]; unfold nv
    rw [mulNo_eval, BitVec.toNat_ofNat]
    have := nv_mask E f 32 (by decide)
    unfold nv at this hμe plp; rw [this, hμe, Nat.mod_eq_of_lt plp]
  have split : μ * nv E f = μ * (nv E f / 2 ^ 32) * 2 ^ 32 + μ * (nv E f % 2 ^ 32) := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
    congr 1
    omega
  have tot : μ * nv E f < 2 ^ 96 := by
    calc μ * nv E f < 2 ^ 32 * 2 ^ 64 := Nat.mul_lt_mul'' hμ hf
      _ = 2 ^ 96 := by decide
  have elo : nv E lo = (nv E hp * 2 ^ 32 % 2 ^ 64 + nv E lp) % 2 ^ 64 := by
    rw [nv_eq E hlo, nv_add, nv_shl]
  have ehi : nv E hi = (nv E hp / 2 ^ 32 + if nv E lo < nv E lp then 1 else 0) % 2 ^ 64 := by
    rw [nv_eq E hhi, nv_add, nv_shr, nv_lower]
  show nv E lo + 2 ^ 64 * nv E hi = μ * nv E f ∧ nv E hi < 2 ^ 32
  rw [split] at tot ⊢
  rw [ehp, elp] at elo ehi
  generalize μ * (nv E f / 2 ^ 32) = P at *
  generalize μ * (nv E f % 2 ^ 32) = Q at *
  split at ehi <;> omega

/-- The low and high words of the product of two words: the halves of `a` are bits `0 .. 31`
and `32 .. 63`, read in place. -/
def mulWW (a b : BExp) : M (BExp × BExp) := do
  let (x0, x1) ← mulWide 0 32 a b
  let (y0, y1) ← mulWide 32 32 a b
  let r0 ← emit (.add x0 (.shl y0 32))
  let r1 ← emit (.add (.add (.add x1 (.shr y0 32)) (.shl y1 32)) (.cmp .Lower r0 x0))
  pure (r0, r1)

theorem mulWW_spec (E : List W) (a b : BExp) :
    Holds E (mulWW a b) fun r => nv E r.1 + 2 ^ 64 * nv E r.2 = nv E a * nv E b := by
  have ha := nv_lt E a
  have hb := nv_lt E b
  refine Holds.bind_ (mulWide_spec E 0 32 a b (by decide)) fun ⟨x0, x1⟩ ⟨ex, bx⟩ =>
    Holds.bind_ (mulWide_spec E 32 32 a b (by decide)) fun ⟨y0, y1⟩ ⟨ey, by1⟩ =>
    Holds.emit_bind fun r0 hr0 => Holds.emit_bind fun r1 hr1 => Holds.pure_ ?_
  simp only [Nat.pow_zero, Nat.div_one] at ex bx ey by1
  have er0 : nv E r0 = (nv E x0 + nv E y0 * 2 ^ 32 % 2 ^ 64) % 2 ^ 64 := by
    rw [nv_eq E hr0, nv_add, nv_shl]
  have er1 : nv E r1 = ((nv E x1 + nv E y0 / 2 ^ 32) % 2 ^ 64 +
      nv E y1 * 2 ^ 32 % 2 ^ 64 + if nv E r0 < nv E x0 then 1 else 0) % 2 ^ 64 := by
    rw [nv_eq E hr1, nv_add, nv_add, nv_add, nv_shr, nv_shl, nv_lower]
    omega
  have split : nv E a * nv E b =
      nv E a % 2 ^ 32 * nv E b + nv E a / 2 ^ 32 % 2 ^ 32 * nv E b * 2 ^ 32 := by
    rw [Nat.mod_eq_of_lt (show nv E a / 2 ^ 32 < 2 ^ 32 by omega), Nat.mul_assoc,
      Nat.mul_comm (nv E b) (2 ^ 32), ← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
    omega
  have tot : nv E a * nv E b < 2 ^ 128 := by
    calc nv E a * nv E b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  show nv E r0 + 2 ^ 64 * nv E r1 = nv E a * nv E b
  rw [split] at tot ⊢
  rw [← ex, ← ey] at tot ⊢
  have := nv_lt E x0
  have := nv_lt E y0
  have := nv_lt E x1
  split at er1 <;> omega

/-! ## Sums and comparisons of several words -/

/-- Words plus words, with a carry chain from `c`: the sum's words and its carry out. A word's
carry out is `s < a`, or `s = a` with `b` or the carry in nonzero. -/
def addL : List BExp → List BExp → BExp → M (List BExp × BExp)
  | a :: xs, b :: ys, c => do
    let s ← emit (.add (.add a b) c)
    let c' ← emit (.or (.cmp .Lower s a)
      (.and (.cmp .Equal s a) (.cmp .NotEqual (.or b c) (.lit 0))))
    let r ← addL xs ys c'
    pure (s :: r.1, r.2)
  | _, _, c => pure ([], c)

private theorem carry_word (a b c : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c ≤ 1) :
    a + b + c = (a + b + c) % 2 ^ 64 +
      2 ^ 64 * (if (a + b + c) % 2 ^ 64 < a ∨ ((a + b + c) % 2 ^ 64 = a ∧ ¬ (b = 0 ∧ c = 0))
        then 1 else 0) := by
  split <;> omega

theorem or_zero_iff (x y : W) : (x ||| y).toNat = 0 ↔ x.toNat = 0 ∧ y.toNat = 0 := by
  rw [BitVec.toNat_or]; exact Nat.or_eq_zero_iff

theorem ne_or_zero (x y : W) :
    wordCmp .NotEqual (x ||| y) (BitVec.ofNat 64 0) = decide (¬ (x.toNat = 0 ∧ y.toNat = 0)) := by
  rw [Bool.eq_iff_iff]
  simp only [wordCmp, bne_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← or_zero_iff]
  constructor
  · intro h1 h2; exact h1 (BitVec.eq_of_toNat_eq h2)
  · intro h1 h2; exact h1 (by rw [h2]; rfl)

theorem addL_spec (E : List W) :
    ∀ (xs ys : List BExp) (c : BExp), xs.length = ys.length → nv E c ≤ 1 →
      Holds E (addL xs ys c) fun r =>
        valL E r.1 + 2 ^ (64 * xs.length) * nv E r.2 = valL E xs + valL E ys + nv E c ∧
          nv E r.2 ≤ 1 ∧ r.1.length = xs.length
  | [], [], c, _, hc => Holds.pure_ ⟨by simp [valL], hc, rfl⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: xs, b :: ys, c, h, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    show Holds E (emit _ >>= fun s => emit _ >>= fun c' =>
      addL xs ys c' >>= fun r => pure (s :: r.1, r.2)) _
    refine Holds.emit_bind fun s hs => Holds.emit_bind fun c' hc' => ?_
    have es : nv E s = (nv E a + nv E b + nv E c) % 2 ^ 64 := by
      rw [nv_eq E hs, nv_add, nv_add]; omega
    have ec' : nv E c' = if nv E s < nv E a ∨ (nv E s = nv E a ∧ ¬ (nv E b = 0 ∧ nv E c = 0))
        then 1 else 0 := by
      have hb : c'.eval E = boolWord (decide (nv E s < nv E a ∨
          (nv E s = nv E a ∧ ¬ (nv E b = 0 ∧ nv E c = 0)))) := by
        rw [hc']
        simp only [ev_or, ev_and, ev_cmp, cmp_lower, cmp_equal, or_bits, and_bits]
        congr 1
        have hne : wordCmp .NotEqual (b.eval E ||| c.eval E) ((BExp.lit 0).eval E) =
            decide (¬ (nv E b = 0 ∧ nv E c = 0)) := ne_or_zero _ _
        rw [hne]
        simp only [← Bool.decide_and, ← Bool.decide_or]
        rfl
      rw [nv_bit E c' _ hb]
      simp only [decide_eq_true_eq]
    have hc'1 : nv E c' ≤ 1 := by rw [ec']; split <;> omega
    refine Holds.bind_ (addL_spec E xs ys c' h hc'1) fun r ⟨er, br, lr⟩ => Holds.pure_ ?_
    refine ⟨?_, br, by simp [lr]⟩
    have key : nv E a + nv E b + nv E c = nv E s + 2 ^ 64 * nv E c' := by
      rw [ec', es]; exact carry_word _ _ _ (nv_lt E a) (nv_lt E b) hc
    simp only [valL, List.length_cons]
    rw [show 64 * (xs.length + 1) = 64 + 64 * xs.length by grind, Nat.pow_add, Nat.mul_assoc]
    calc nv E s + 2 ^ 64 * valL E r.1 + 2 ^ 64 * (2 ^ (64 * xs.length) * nv E r.2)
        = nv E s + 2 ^ 64 * (valL E r.1 + 2 ^ (64 * xs.length) * nv E r.2) := by grind
      _ = nv E s + 2 ^ 64 * (valL E xs + valL E ys + nv E c') := by rw [er]
      _ = nv E a + 2 ^ 64 * valL E xs + (nv E b + 2 ^ 64 * valL E ys) + nv E c := by
        rw [Nat.mul_add, Nat.mul_add]; omega

/-- Equal numbers, as a bit. -/
def eqL : List BExp → List BExp → BExp
  | a :: xs, b :: ys => .and (.cmp .Equal a b) (eqL xs ys)
  | _, _ => .lit 1

/-- `xs < ys` as numbers, as a bit. -/
def ltL : List BExp → List BExp → BExp
  | a :: xs, b :: ys => .or (ltL xs ys) (.and (eqL xs ys) (.cmp .Lower a b))
  | _, _ => .lit 0

/-- `xs ≤ ys` as numbers, as a bit. -/
def leL (xs ys : List BExp) : BExp := .xor (ltL ys xs) (.lit 1)

theorem eqL_eval (E : List W) : ∀ (xs ys : List BExp), xs.length = ys.length →
    (eqL xs ys).eval E = boolWord (decide (valL E xs = valL E ys))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [eqL, ev_and, ev_cmp, cmp_equal, eqL_eval E xs ys h, and_bits, ← Bool.decide_and]
    congr 1
    have := nv_lt E a
    have := nv_lt E b
    simp only [valL]
    exact decide_iff (by unfold nv at *; constructor <;> intro h <;> omega)

theorem ltL_eval (E : List W) : ∀ (xs ys : List BExp), xs.length = ys.length →
    (ltL xs ys).eval E = boolWord (decide (valL E xs < valL E ys))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [ltL, ev_or, ev_and, ev_cmp, cmp_lower, ltL_eval E xs ys h, eqL_eval E xs ys h,
      and_bits, or_bits, ← Bool.decide_and, ← Bool.decide_or]
    congr 1
    have := nv_lt E a
    have := nv_lt E b
    simp only [valL]
    exact decide_iff (by unfold nv at *; constructor <;> intro h <;> omega)

theorem leL_eval (E : List W) (xs ys : List BExp) (h : xs.length = ys.length) :
    (leL xs ys).eval E = boolWord (decide (valL E xs ≤ valL E ys)) := by
  simp only [leL, ev_xor, ltL_eval E ys xs h.symm, BExp.lit, ev_const]
  rw [show (BitVec.ofNat 64 1) = 1#64 from rfl, not_bit]
  congr 1
  by_cases p : valL E ys < valL E xs <;> simp [p] <;> omega

/-! ## Products of several words -/

/-- The two-word products of each word of `xs` by one number, by `mul`. -/
def mulParts (mul : BExp → M (BExp × BExp)) : List BExp → M (List (BExp × BExp))
  | [] => pure []
  | a :: xs => do
    let p ← mul a
    let ps ← mulParts mul xs
    pure (p :: ps)

theorem mulParts_spec (E : List W) (mul : BExp → M (BExp × BExp)) (β : Nat)
    (hmul : ∀ a, Holds E (mul a) fun r => nv E r.1 + 2 ^ 64 * nv E r.2 = nv E a * β) :
    ∀ xs : List BExp, Holds E (mulParts mul xs) fun ps =>
      valL E (ps.map Prod.fst) + 2 ^ 64 * valL E (ps.map Prod.snd) = valL E xs * β ∧
        ps.length = xs.length
  | [] => Holds.pure_ (by simp [valL])
  | a :: xs => by
    show Holds E (mul a >>= fun p => mulParts mul xs >>= fun ps => pure (p :: ps)) _
    refine Holds.bind_ (hmul a) fun p ep =>
      Holds.bind_ (mulParts_spec E mul β hmul xs) fun ps ⟨eps, lps⟩ =>
      Holds.pure_ ⟨?_, by simp [lps]⟩
    simp only [List.map_cons, valL]
    calc nv E p.1 + 2 ^ 64 * valL E (ps.map Prod.fst) +
          2 ^ 64 * (nv E p.2 + 2 ^ 64 * valL E (ps.map Prod.snd))
        = (nv E p.1 + 2 ^ 64 * nv E p.2) +
            2 ^ 64 * (valL E (ps.map Prod.fst) + 2 ^ 64 * valL E (ps.map Prod.snd)) := by grind
      _ = (nv E a + 2 ^ 64 * valL E xs) * β := by rw [ep, eps]; grind

/-- Several words times one number below `2 ^ 64`, by `mul`: one word more. -/
def mulRow (mul : BExp → M (BExp × BExp)) (xs : List BExp) : M (List BExp) := do
  let ps ← mulParts mul xs
  let r ← addL (ps.map Prod.fst ++ [.lit 0]) (.lit 0 :: ps.map Prod.snd) (.lit 0)
  pure r.1

theorem mulRow_spec (E : List W) (mul : BExp → M (BExp × BExp)) (β : Nat) (hβ : β < 2 ^ 64)
    (hmul : ∀ a, Holds E (mul a) fun r => nv E r.1 + 2 ^ 64 * nv E r.2 = nv E a * β)
    (xs : List BExp) :
    Holds E (mulRow mul xs) fun r => valL E r = valL E xs * β ∧ r.length = xs.length + 1 := by
  refine Holds.bind_ (mulParts_spec E mul β hmul xs) fun ps ⟨eps, lps⟩ => ?_
  have z : nv E (.lit 0) = 0 := rfl
  refine Holds.bind_ (addL_spec E _ _ _ (by simp [lps]) (by rw [z]; omega)) fun r ⟨er, _, lr⟩ =>
    Holds.pure_ ?_
  simp only [List.length_append, List.length_map, List.length_singleton, lps] at er lr
  rw [valL_append, valL, z] at er
  simp only [valL, List.length_map, lps, z] at er
  have bound : valL E xs * β < 2 ^ (64 * (xs.length + 1)) := by
    rw [show 64 * (xs.length + 1) = 64 * xs.length + 64 by grind, Nat.pow_add]
    exact Nat.mul_lt_mul'' (valL_lt E xs) hβ
  have hr : valL E r.1 + 2 ^ (64 * (xs.length + 1)) * nv E r.2 = valL E xs * β := by
    rw [er, ← eps]; grind
  have r0 : nv E r.2 = 0 := by
    rcases Nat.eq_zero_or_pos (nv E r.2) with h | h
    · exact h
    · have : 2 ^ (64 * (xs.length + 1)) ≤ 2 ^ (64 * (xs.length + 1)) * nv E r.2 :=
        Nat.le_mul_of_pos_right _ h
      omega
  refine ⟨?_, lr⟩
  rw [r0, Nat.mul_zero, Nat.add_zero] at hr
  exact hr

/-- Several words times a word. -/
def rowW (xs : List BExp) (b : BExp) : M (List BExp) := mulRow (fun a => mulWW a b) xs

theorem rowW_spec (E : List W) (xs : List BExp) (b : BExp) :
    Holds E (rowW xs b) fun r => valL E r = valL E xs * nv E b ∧ r.length = xs.length + 1 :=
  mulRow_spec E _ (nv E b) (nv_lt E b) (fun a => mulWW_spec E a b) xs

/-- Several words times a word below `2 ^ n`, `n ≤ 32`: half the terms of `rowW`. -/
def rowN (n : Nat) (xs : List BExp) (b : BExp) : M (List BExp) :=
  mulRow (fun a => mulWide 0 n b a) xs

theorem rowN_spec (E : List W) (n : Nat) (xs : List BExp) (b : BExp) (hb : nv E b < 2 ^ n)
    (hn : n ≤ 32) :
    Holds E (rowN n xs b) fun r => valL E r = valL E xs * nv E b ∧ r.length = xs.length + 1 :=
  mulRow_spec E _ (nv E b) (nv_lt E b)
    (fun a => (mulWide_spec E 0 n b a hn).mono fun r h => by
      rw [h.1, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb, Nat.mul_comm]) xs

/-- A number times `β₀ + 2 ^ 64 · β₁`, from its products by `β₀` and by `β₁`: two words more. -/
def mulL2 (r0 r1 : M (List BExp)) : M (List BExp) := do
  let x0 ← r0
  let x1 ← r1
  let r ← addL (x0 ++ [.lit 0]) (.lit 0 :: x1) (.lit 0)
  pure r.1

theorem mulL2_spec (E : List W) (r0 r1 : M (List BExp)) (X β₀ β₁ k : Nat) (hX : X < 2 ^ (64 * k))
    (hβ₀ : β₀ < 2 ^ 64) (hβ₁ : β₁ < 2 ^ 64)
    (h0 : Holds E r0 fun r => valL E r = X * β₀ ∧ r.length = k + 1)
    (h1 : Holds E r1 fun r => valL E r = X * β₁ ∧ r.length = k + 1) :
    Holds E (mulL2 r0 r1) fun r => valL E r = X * (β₀ + 2 ^ 64 * β₁) ∧ r.length = k + 2 := by
  refine Holds.bind_ h0 fun x0 ⟨e0, l0⟩ => Holds.bind_ h1 fun x1 ⟨e1, l1⟩ => ?_
  have z : nv E (.lit 0) = 0 := rfl
  refine Holds.bind_ (addL_spec E _ _ _ (by simp [l0, l1]) (by rw [z]; omega)) fun r ⟨er, _, lr⟩ =>
    Holds.pure_ ?_
  simp only [List.length_append, List.length_singleton, l0] at er lr
  rw [valL_append, l0] at er
  simp only [valL, z] at er
  have bound : X * (β₀ + 2 ^ 64 * β₁) < 2 ^ (64 * (k + 2)) := by
    rw [show 64 * (k + 2) = 64 * k + 128 by grind, Nat.pow_add]
    apply Nat.mul_lt_mul'' hX
    omega
  have hr : valL E r.1 + 2 ^ (64 * (k + 1 + 1)) * nv E r.2 = X * (β₀ + 2 ^ 64 * β₁) := by
    rw [er, e0, e1]; grind
  rw [show k + 1 + 1 = k + 2 by grind] at hr
  have r0 : nv E r.2 = 0 := by
    rcases Nat.eq_zero_or_pos (nv E r.2) with h | h
    · exact h
    · have : 2 ^ (64 * (k + 2)) ≤ 2 ^ (64 * (k + 2)) * nv E r.2 :=
        Nat.le_mul_of_pos_right _ h
      omega
  refine ⟨?_, by rw [lr]⟩
  rw [r0, Nat.mul_zero, Nat.add_zero] at hr
  exact hr

/-! ## Quotient checks -/

/-- **A quotient check holds of the quotient and of nothing else.** -/
theorem quot_iff (q D N : Nat) (hD : 0 < D) : (q * D ≤ N ∧ N < q * D + D) ↔ q = N / D := by
  constructor
  · rintro ⟨h1, h2⟩
    apply Nat.le_antisymm
    · exact (Nat.le_div_iff_mul_le hD).mpr h1
    · have : N / D < q + 1 := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [Nat.add_mul]; omega)
      omega
  · rintro rfl
    refine ⟨Nat.div_mul_le_self N D, ?_⟩
    have h := Nat.lt_div_mul_add (a := N) hD
    omega

/-- The bit of `P ≤ N < P + D`, for `P = q * D` given exactly: the check of a quotient hint `q`
of `N` by `D`. -/
def divBit (P D N : List BExp) : M BExp := do
  let r ← addL P (pad P.length D) (.lit 0)
  pure (.and (leL P (pad P.length N)) (ltL (pad (P.length + 1) N) (r.1 ++ [r.2])))

theorem divBit_spec (E : List W) (P D N : List BExp) (hD : D.length ≤ P.length)
    (hN : N.length ≤ P.length) :
    Holds E (divBit P D N) fun b =>
      b.eval E = boolWord (decide (valL E P ≤ valL E N ∧ valL E N < valL E P + valL E D)) := by
  have z : nv E (.lit 0) = 0 := rfl
  refine Holds.bind_ (addL_spec E P (pad P.length D) (.lit 0) (pad_length _ _ hD).symm
    (by rw [z]; omega)) fun r ⟨er, _, lr⟩ => Holds.pure_ ?_
  rw [valL_pad, z, Nat.add_zero] at er
  have hlen : (pad (P.length + 1) N).length = (r.1 ++ [r.2]).length := by
    rw [pad_length _ _ (by omega)]; simp [lr]
  have vr : valL E (r.1 ++ [r.2]) = valL E P + valL E D := by
    rw [valL_append, lr]; simp only [valL, Nat.mul_zero, Nat.add_zero]; exact er
  simp only [ev_and, leL_eval E P _ (pad_length _ _ hN).symm, ltL_eval E _ _ hlen, valL_pad, vr,
    and_bits, ← Bool.decide_and]

/-! ## Shifts by a variable amount -/

/-- Bit `j` of `s`. -/
def bitOf (s : BExp) (j : Nat) : BExp := .and (.shr s j) (.lit 1)

theorem bitOf_eval (E : List W) (s : BExp) (j : Nat) :
    (bitOf s j).eval E = boolWord (decide (nv E s / 2 ^ j % 2 = 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bitOf, ev_and, ev_shr, BExp.lit, ev_const, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, boolWord_toNat, nv]
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one ((s.eval E).toNat / 2 ^ j) with h | h <;> simp [h]

/-- `x` shifted right by the low `j` bits of `s`, one stage per bit. -/
def shrB (s : BExp) : Nat → BExp → M BExp
  | 0, x => pure x
  | j + 1, x => do
    let y ← shrB s j x
    emit (sel (bitOf s j) (.shr y (2 ^ j)) y)

theorem shrB_spec (E : List W) (s : BExp) : ∀ (j : Nat) (x : BExp),
    Holds E (shrB s j x) fun r => nv E r = nv E x / 2 ^ (nv E s % 2 ^ j)
  | 0, x => Holds.pure_ (by simp [Nat.mod_one])
  | j + 1, x => by
    refine Holds.bind_ (shrB_spec E s j x) fun y ey => Holds.mono (Holds.emit_ _) fun r er => ?_
    have hm : nv E s % 2 ^ (j + 1) = nv E s % 2 ^ j + 2 ^ j * (nv E s / 2 ^ j % 2) :=
      Nat.mod_pow_succ
    rw [nv_eq E er, nv_sel E _ _ _ _ (bitOf_eval E s j), hm, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, ← ey]
    by_cases b : nv E s / 2 ^ j % 2 = 1
    · rw [ifT (by simpa using b), b, Nat.mul_one, nv_shr]
    · rw [ifF (by simpa using b), show nv E s / 2 ^ j % 2 = 0 by omega, Nat.mul_zero,
        Nat.pow_zero, Nat.div_one]

/-- `x` shifted left by the low `j` bits of `s`, one stage per bit. -/
def shlB (s : BExp) : Nat → BExp → M BExp
  | 0, x => pure x
  | j + 1, x => do
    let y ← shlB s j x
    emit (sel (bitOf s j) (.shl y (2 ^ j)) y)

theorem shlB_spec (E : List W) (s : BExp) : ∀ (j : Nat) (x : BExp),
    Holds E (shlB s j x) fun r => nv E r = nv E x * 2 ^ (nv E s % 2 ^ j) % 2 ^ 64
  | 0, x => Holds.pure_ (by simp [Nat.mod_one, Nat.mod_eq_of_lt (nv_lt E x)])
  | j + 1, x => by
    refine Holds.bind_ (shlB_spec E s j x) fun y ey => Holds.mono (Holds.emit_ _) fun r er => ?_
    have hm : nv E s % 2 ^ (j + 1) = nv E s % 2 ^ j + 2 ^ j * (nv E s / 2 ^ j % 2) :=
      Nat.mod_pow_succ
    rw [nv_eq E er, nv_sel E _ _ _ _ (bitOf_eval E s j), hm, Nat.pow_add]
    by_cases b : nv E s / 2 ^ j % 2 = 1
    · rw [ifT (by simpa using b), b, Nat.mul_one, nv_shl, ey, Nat.mod_mul_mod, Nat.mul_assoc]
    · rw [ifF (by simpa using b), show nv E s / 2 ^ j % 2 = 0 by omega, Nat.mul_zero,
        Nat.pow_zero, Nat.mul_one, ey]

/-- One stage of a two-word right shift by `2 ^ j < 64`. -/
def shr2Stage (lo hi : BExp) (j : Nat) : BExp × BExp :=
  (.add (.shr lo (2 ^ j)) (.shl hi (64 - 2 ^ j)), .shr hi (2 ^ j))

/-- A two-word number `(lo, hi)` shifted right by the low `j ≤ 6` bits of `s`, one stage per bit:
stages `0 .. 5` shift by `2 ^ j` across the words, stage `6` moves the high word down. -/
def shr2B (s : BExp) : Nat → BExp × BExp → M (BExp × BExp)
  | 0, x => pure x
  | j + 1, x => do
    let y ← shr2B s j x
    if j < 6 then do
      let st := shr2Stage y.1 y.2 j
      let lo ← emit (sel (bitOf s j) st.1 y.1)
      let hi ← emit (sel (bitOf s j) st.2 y.2)
      pure (lo, hi)
    else do
      let lo ← emit (sel (bitOf s j) y.2 y.1)
      let hi ← emit (sel (bitOf s j) (.lit 0) y.2)
      pure (lo, hi)

private theorem shr2_stage_val (lo hi k : Nat) (hk1 : 1 ≤ k) (hk : k < 64) (hlo : lo < 2 ^ 64) :
    (lo / 2 ^ k + hi * 2 ^ (64 - k) % 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (hi / 2 ^ k) =
      (lo + 2 ^ 64 * hi) / 2 ^ k := by
  have e64 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  -- hi = (hi / 2^k) * 2^k + hi % 2^k
  have hsplit := Nat.div_add_mod hi (2 ^ k)
  have m1 : hi * 2 ^ (64 - k) % 2 ^ 64 = hi % 2 ^ k * 2 ^ (64 - k) := by
    rw [e64, Nat.mul_mod_mul_right]
  have lt1 : lo / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm, ← e64]; exact hlo
  have lt2 : hi % 2 ^ k * 2 ^ (64 - k) + 2 ^ (64 - k) ≤ 2 ^ 64 := by
    rw [e64, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hpos)
  rw [m1, Nat.mod_eq_of_lt (by omega)]
  -- (lo + 2^64 hi) / 2^k
  have : lo + 2 ^ 64 * hi = lo + 2 ^ k * (2 ^ (64 - k) * hi) := by rw [e64, Nat.mul_assoc]
  rw [this, Nat.add_mul_div_left _ _ hpos]
  conv => rhs; rw [← hsplit]
  rw [e64]
  grind

theorem shr2B_spec (E : List W) (s : BExp) : ∀ (j : Nat) (x : BExp × BExp), j ≤ 7 →
    Holds E (shr2B s j x) fun r =>
      nv E r.1 + 2 ^ 64 * nv E r.2 = (nv E x.1 + 2 ^ 64 * nv E x.2) / 2 ^ (nv E s % 2 ^ j)
  | 0, x, _ => Holds.pure_ (by simp [Nat.mod_one])
  | j + 1, x, hj => by
    show Holds E (shr2B s j x >>= fun y => if j < 6 then _ else _) _
    refine Holds.bind_ (shr2B_spec E s j x (by omega)) fun y ey => ?_
    have bit := bitOf_eval E s j
    have hpow : (nv E x.1 + 2 ^ 64 * nv E x.2) / 2 ^ (nv E s % 2 ^ (j + 1)) =
        (nv E y.1 + 2 ^ 64 * nv E y.2) / 2 ^ (2 ^ j * (nv E s / 2 ^ j % 2)) := by
      have hm : nv E s % 2 ^ (j + 1) = nv E s % 2 ^ j + 2 ^ j * (nv E s / 2 ^ j % 2) :=
        Nat.mod_pow_succ
      rw [hm, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← ey]
    rw [hpow]
    have hy1 := nv_lt E y.1
    split
    · rename_i hj6
      refine Holds.emit_bind fun lo hlo => Holds.emit_bind fun hi hhi => Holds.pure_ ?_
      show nv E lo + 2 ^ 64 * nv E hi = _
      rw [nv_eq E hlo, nv_eq E hhi, nv_sel E _ _ _ _ bit, nv_sel E _ _ _ _ bit]
      have hk1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hk : 2 ^ j < 64 := by
        calc 2 ^ j < 2 ^ 6 := Nat.pow_lt_pow_right (by decide) hj6
          _ = 64 := by decide
      by_cases b : nv E s / 2 ^ j % 2 = 1
      · rw [ifT (by simpa using b), ifT (by simpa using b), b, Nat.mul_one]
        simp only [shr2Stage, nv_add, nv_shr, nv_shl]
        exact shr2_stage_val _ _ _ hk1 hk hy1
      · rw [ifF (by simpa using b), ifF (by simpa using b),
          show nv E s / 2 ^ j % 2 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    · rename_i hj6
      have j6 : j = 6 := by omega
      subst j6
      refine Holds.emit_bind fun lo hlo => Holds.emit_bind fun hi hhi => Holds.pure_ ?_
      show nv E lo + 2 ^ 64 * nv E hi = _
      rw [nv_eq E hlo, nv_eq E hhi, nv_sel E _ _ _ _ bit, nv_sel E _ _ _ _ bit]
      by_cases b : nv E s / 2 ^ 6 % 2 = 1
      · rw [ifT (by simpa using b), ifT (by simpa using b), b, Nat.mul_one,
          nv_lit E 0 (by decide), Nat.mul_zero, Nat.add_zero,
          show (2 : Nat) ^ (2 ^ 6) = 2 ^ 64 by decide, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hy1, Nat.zero_add]
      · rw [ifF (by simpa using b), ifF (by simpa using b),
          show nv E s / 2 ^ 6 % 2 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

#assert_std_axioms sat_append bound_sat bound_getD Holds.bind_ Holds.emit_bind valL_lt valL_append
  sel_eval mulNo_eval mulN_eval nv_mulN mulWide_spec mulWW_spec addL_spec eqL_eval ltL_eval leL_eval
  mulParts_spec mulRow_spec rowW_spec rowN_spec mulL2_spec quot_iff divBit_spec bitOf_eval shrB_spec shlB_spec
  shr2B_spec

end PanZk.Layerless.ChainWords
