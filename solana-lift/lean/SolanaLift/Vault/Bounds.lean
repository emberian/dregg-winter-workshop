-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.System

/-!
# How large a symbol can be, and where a pointer of which that is known points

A handler that goes by an index writes at an address that is no constant. What it found of the index says how far that is from one (`V.most`), and so in which bytes of a region the write is (`V.place`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- `v` is no more than the first less the second, by this alone. -/
def upper (v : V) : List Fact → Option (V × Nat)
  | [f] => if f.a = v ∧ f.is = true then (match f.op with | .le | .eq => some (f.b, 0) | .lt => some (f.b, 1) | _ => none) else none
  | _ => none

/-- `v` is no less than this. -/
def lower (v : V) : List Fact → Option Nat
  | [f] =>
    if f.b = v ∧ f.is = true then (match f.op, f.a with | .le, .lit x => some x.toNat | .lt, .lit x => some (x.toNat + 1) | _, _ => none)
    else if f = ⟨.ne, v, .lit 0, true⟩ then some 1 else none
  | _ => none

/-- The same, by the facts of `v` or of what it is less than another; `most` says it of those. -/
def toldMost (fs : List (List Fact)) (most : V → Option Nat) (v : V) : Option Nat :=
  match fs.findSome? (upper v) with
  | some (b, d) => (most b).map (· - d)
  | none => match v with
    | .bin .sub a (.lit k) => if fs.any (fun c => match lower a c with | some x => decide (k.toNat ≤ x) | none => false) then (most a).map (· - k.toNat) else none
    | _ => none

/-- The largest word of a width. -/
def topOf : MemWidth → Nat
  | .b1 => 0xff | .b2 => 0xffff | .b4 => 0xffffffff | .b8 => 0xffffffffffffffff

/-- Of two words by theirs. -/
def binMost (most : V → Option Nat) (op : Bop) (a b : V) : Option Nat :=
  match op, b with
  | .and, .lit m => some m.toNat
  | .rsh, .lit s => some (((most a).getD (topOf .b8)) / 2 ^ (s.toNat % 64))
  | .lsh, .lit s => (most a).bind fun m => if m * 2 ^ (s.toNat % 64) < 2 ^ 64 then some (m * 2 ^ (s.toNat % 64)) else none
  | .add, b => (most a).bind fun x => (most b).bind fun y => if x + y < 2 ^ 64 then some (x + y) else none
  | _, _ => none

/-- The most that `v` can be, by what was found. -/
def V.most (fs : List (List Fact)) : Nat → V → Option Nat
  | 0, _ => none
  | _ + 1, .lit x => some x.toNat
  | n + 1, .low w a => some (min ((toldMost fs (V.most fs n) (.low w a)).getD (topOf w)) (topOf w))
  | n + 1, .old w r o => some (min ((toldMost fs (V.most fs n) (.old w r o)).getD (topOf w)) (topOf w))
  | n + 1, .bin op a b => match binMost (V.most fs n) op a b with
    | some m => some m
    | none => toldMost fs (V.most fs n) (.bin op a b)
  | n + 1, v => toldMost fs (V.most fs n) v

section
variable {ε : Env} {U : List Nat} {fs : List (List Fact)}

theorem wordOf_most (b : UInt64 → UInt8) (a : UInt64) (w : MemWidth) : (wordOf b a w).toNat ≤ topOf w := by
  cases w
  · show (UInt8.toUInt64 _).toNat ≤ 255; rw [UInt8.toNat_toUInt64]; have := (b a).toNat_lt; omega
  · show (UInt16.toUInt64 _).toNat ≤ 65535; rw [UInt16.toNat_toUInt64]
    exact Nat.le_of_lt_succ (UInt16.toNat_lt _)
  · show (UInt32.toUInt64 _).toNat ≤ 4294967295; rw [UInt32.toNat_toUInt64]
    exact Nat.le_of_lt_succ (UInt32.toNat_lt _)
  · exact Nat.le_of_lt_succ (UInt64.toNat_lt _)

theorem old_most (F : Flat ε.g0) (w : MemWidth) (r o : Nat) : ((V.old w r o).val ε).toNat ≤ topOf w := by
  show ((ε.g0.load w (ε.at_ r o)).getD 0).toNat ≤ _
  cases e : ε.g0.load w (ε.at_ r o) with
  | none => exact Nat.zero_le _
  | some x => rw [Option.getD_some, (load_some F e).2]; exact wordOf_most _ _ _

theorem upper_ok (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {v b : V} {d : Nat} (h : fs.findSome? (upper v) = some (b, d)) : (v.val ε).toNat ≤ (V.val ε b).toNat - d := by
  obtain ⟨l, hl, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨f, hf, q⟩ := H l hl
  unfold upper at e
  split at e
  · rename_i f'
    cases List.mem_singleton.1 hf
    split at e
    · rename_i c
      obtain ⟨rfl, c⟩ := c
      unfold Fact.holds at q; rw [c] at q
      split at e
      · rename_i o; cases e; rw [o] at q
        simpa [evalJcc64, UInt64.le_iff_toNat_le] using q
      · rename_i o; cases e; rw [o] at q
        have : f.a.val ε = f.b.val ε := by simpa [evalJcc64] using q
        rw [this]; omega
      · rename_i o; cases e; rw [o] at q
        have : (f.a.val ε).toNat < (f.b.val ε).toNat := by simpa [evalJcc64, UInt64.lt_iff_toNat_lt] using q
        omega
      · cases e
    · cases e
  · cases e

theorem lower_ok (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {v : V} {l : List Fact} {k : Nat} (hl : l ∈ fs) (e : lower v l = some k) : k ≤ (v.val ε).toNat := by
  obtain ⟨f, hf, q⟩ := H l hl
  unfold lower at e
  split at e
  · rename_i f'
    cases List.mem_singleton.1 hf
    split at e
    · rename_i c
      obtain ⟨rfl, c⟩ := c
      unfold Fact.holds at q; rw [c] at q
      split at e
      · rename_i x o a; cases e; rw [o, a] at q
        simpa [evalJcc64, UInt64.le_iff_toNat_le, V.val] using q
      · rename_i x o a; cases e; rw [o, a] at q
        have : x.toNat < (f.b.val ε).toNat := by simpa [evalJcc64, UInt64.lt_iff_toNat_lt, V.val] using q
        omega
      · cases e
    · split at e
      · rename_i c; subst c; cases e
        have : v.val ε ≠ 0 := by simpa [Fact.holds, evalJcc64, V.val] using q
        exact Nat.pos_of_ne_zero fun z => this (UInt64.toNat_inj.mp z)
      · cases e
  · cases e

theorem and63 (s : UInt64) : (s &&& 63).toNat % 64 = s.toNat % 64 := by
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem toldMost_ok (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {most : V → Option Nat} (ih : ∀ v m, most v = some m → (v.val ε).toNat ≤ m) {v : V} {m : Nat} (h : toldMost fs most v = some m) : (v.val ε).toNat ≤ m := by
  unfold toldMost at h
  split at h
  · rename_i b d e
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have := upper_ok H e; have := ih _ _ hx; omega
  · split at h
    · rename_i a' k
      split at h
      · rename_i c
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨x, hx, rfl⟩ := h
        obtain ⟨l, hl, q⟩ := List.any_eq_true.1 c
        split at q
        · rename_i z e
          have := lower_ok H hl e; have := ih _ _ hx; have := of_decide_eq_true q
          show (_ - a' : UInt64).toNat ≤ _
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
        · cases q
      · cases h
    · cases h

theorem binMost_ok {most : V → Option Nat} (ih : ∀ v m, most v = some m → (v.val ε).toNat ≤ m) {op : Bop} {a b : V} {m : Nat} (h : binMost most op a b = some m) : ((V.bin op a b).val ε).toNat ≤ m := by
  unfold binMost at h
  split at h
  · rename_i k; cases h
    show (a.val ε &&& k).toNat ≤ _
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  · rename_i k; cases h
    show (a.val ε >>> (k &&& 63)).toNat ≤ _
    rw [UInt64.toNat_shiftRight, and63, Nat.shiftRight_eq_div_pow]
    refine Nat.div_le_div_right ?_
    cases e : most a with
    | none => exact Nat.le_of_lt_succ (UInt64.toNat_lt _)
    | some x => exact ih _ _ e
  · rename_i k
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h
    · cases h
      show (a.val ε <<< (k &&& 63)).toNat ≤ _
      rw [UInt64.toNat_shiftLeft, and63, Nat.shiftLeft_eq]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ (ih _ _ hx))
    · cases h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    · cases h
      have := ih _ _ hx; have := ih _ _ hy
      show (V.val ε _ + V.val ε _).toNat ≤ _
      rw [UInt64.toNat_add]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
    · cases h
  · cases h

theorem V.most_ok (F : Flat ε.g0) (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) : ∀ (n : Nat) (v : V) (m : Nat), V.most fs n v = some m → (v.val ε).toNat ≤ m
  | 0, _, _, h => by cases h
  | n + 1, .lit x, m, h => by cases h; exact Nat.le_refl _
  | n + 1, .low w a, m, h => by
    simp only [V.most, Option.some.injEq] at h
    subst h
    refine Nat.le_min.mpr ⟨?_, wordOf_most _ _ _⟩
    cases e : toldMost fs (V.most fs n) _ with
    | some m => exact toldMost_ok H (V.most_ok F H n) e
    | none => exact wordOf_most _ _ _
  | n + 1, .old w r o, m, h => by
    simp only [V.most, Option.some.injEq] at h
    subst h
    refine Nat.le_min.mpr ⟨?_, old_most F _ _ _⟩
    cases e : toldMost fs (V.most fs n) _ with
    | some m => exact toldMost_ok H (V.most_ok F H n) e
    | none => exact old_most F _ _ _
  | n + 1, .bin op a b, m, h => by
    simp only [V.most] at h
    split at h
    · rename_i e; cases h; exact binMost_ok (V.most_ok F H n) e
    · exact toldMost_ok H (V.most_ok F H n) h
  | n + 1, .ptr r o, m, h => toldMost_ok H (V.most_ok F H n) h
  | n + 1, .new k, m, h => toldMost_ok H (V.most_ok F H n) h

/-- A pointer into a region: which, from where, and how much further at most. -/
def V.place (fs : List (List Fact)) : V → Option (Nat × Nat × Nat)
  | .ptr r o => some (r, o, 0)
  | .lit v => if heap ≤ v.toNat ∧ v.toNat < heap + 32768 then some (0, v.toNat - heap, 0) else none
  | .bin .add a b => (a.place fs).bind fun (r, o, u) => (b.most fs 6).map fun m => (r, o, u + m)
  | _ => none

theorem V.place_ok (F : Flat ε.g0) (hb : ε.base 0 = heap) (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) : ∀ {v : V} {r o u : Nat}, v.place fs = some (r, o, u) → ∃ i, i ≤ u ∧ v.val ε = ε.at_ r (o + i)
  | .ptr r o, _, _, _, h => by cases h; exact ⟨0, Nat.le_refl _, rfl⟩
  | .lit v, r, o, u, h => by
    unfold V.place at h
    split at h
    · rename_i c
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have : ε.base 0 + (v.toNat - heap + 0) = v.toNat := by rw [hb]; omega
      exact ⟨0, Nat.le_refl _, ((congrArg UInt64.ofNat this).trans UInt64.ofNat_toNat).symm⟩
    · cases h
  | .bin .add a b, r, o, u, h => by
    simp only [V.place, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨r', o', u'⟩, ha, m, hm, rfl, rfl, rfl⟩ := h
    obtain ⟨i, hi, e⟩ := V.place_ok F hb H ha
    have := V.most_ok F H _ _ _ hm
    dsimp only at hi e ⊢
    refine ⟨i + (V.val ε b).toNat, by omega, ?_⟩
    show a.val ε + b.val ε = .ofNat (ε.base r' + (o' + (i + (V.val ε b).toNat)))
    rw [e, show ε.base r' + (o' + (i + (V.val ε b).toNat)) = ε.base r' + (o' + i) + (V.val ε b).toNat by omega, ← ofNat_add, UInt64.ofNat_toNat]; rfl
  | .old .., _, _, _, h | .new _, _, _, _, h | .low .., _, _, _, h => by cases h
  | .bin .sub _ _, _, _, _, h | .bin .mul _ _, _, _, _, h | .bin .and _ _, _, _, _, h | .bin .or _ _, _, _, _, h | .bin .xor _ _, _, _, _, h | .bin .lsh _ _, _, _, _, h | .bin .rsh _ _, _, _, _, h | .bin .arsh _ _, _, _, _, h | .bin .div _ _, _, _, _, h | .bin .mod _ _, _, _, _, h => by cases h

/-- The bytes in which `n` bytes at `v + o` are, where that is in a region that a handler may write. -/
def wide (U : List Nat) (fs : List (List Fact)) (v : V) (o n : Nat) : Option Span :=
  if o < 32768 then (v.place fs).bind fun (r, p, u) => let x : Span := ⟨r, p + o, some (u + n)⟩; if x.fits U then some x else none else none

theorem wide_ok (L : Lay ε.base ε.ext U) (F : Flat ε.g0) (H : ∀ l ∈ fs, ∃ f ∈ l, f.holds ε) {v : V} {o n : Nat} {x : Span} (h : wide U fs v o n = some x) :
    x.fits U = true ∧ (x.range ε.base ε.ext).1 ≤ (v.val ε + off (.ofNat o)).toNat ∧ (v.val ε + off (.ofNat o)).toNat + n ≤ (x.range ε.base ε.ext).1 + (x.range ε.base ε.ext).2 := by
  unfold wide at h
  split at h
  · rename_i ho
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨r, p, u⟩, hp, h⟩ := h
    dsimp only at h
    split at h
    · rename_i f; cases h
      obtain ⟨i, hi, e⟩ := V.place_ok F L.heap H hp
      have f' := f
      simp only [Span.fits, Option.getD_some, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at f'
      have := L.small r f'.1.1; have := L.wide r f'.1.1
      have q : (v.val ε + off (.ofNat o)).toNat = ε.base r + (p + i) + o := by
        rw [e]; show (UInt64.ofNat (ε.base r + (p + i)) + _).toNat = _
        rw [ofNat_off _ ho, lit_toNat (by omega)]
      refine ⟨f, ?_, ?_⟩ <;> rw [q] <;> simp only [Span.range, Span.cell, Cell.range] <;> omega
    · cases h
  · cases h
end

#assert_std_axioms V.most_ok V.place_ok wide_ok
end SolanaLift.Vault
