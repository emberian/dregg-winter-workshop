-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std

/-!
Arithmetic underlying mix in BankGate.sol (retired; in Git at fe6d9a543). Eight packed 32-bit lanes per
half of each word. Each coordinate is decoded as a little-endian u16.
The native EVM uses checked + and -; these bounds are needed as well
as correctness modulo 2^16. No claim of compiler refinement.
-/
namespace BankMix
set_option autoImplicit false
abbrev base := 65536
abbrev radix := 4294967296

def word (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => x + radix * acc) 0

theorem cons (x : Nat) (xs : List Nat) : word (x :: xs) = x + radix * word xs := rfl

theorem fits {xs : List Nat} (h : ∀ x ∈ xs, x < radix) :
    word xs < radix ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [cons,List.length_cons,Nat.pow_succ,Nat.mul_comm _ radix]
    unfold radix at *
    omega

def bias (n : Nat) := word (List.replicate n base)
def good (xs : List Nat) := ∀ x ∈ xs, x < base

def add (a b : List Nat) := List.zipWith (fun x y => x + base + y) a b
def sub (a b : List Nat) := List.zipWith (fun x y => x - y) a b
def low (a : List Nat) := a.map (· % base)

theorem add_eq {a b : List Nat} (h : a.length = b.length) :
    word (add a b) = word a + bias a.length + word b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [word,add,bias]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have step := ih (b:=b) (by simpa using h)
      simp only [bias,List.length_cons,List.replicate_succ,add,List.zipWith_cons_cons,cons] at *
      unfold radix at *
      omega

theorem mix_eq {a b c : List Nat} (ab : a.length = b.length)
    (ac : a.length = c.length) (hc : good c) :
    word (sub (add a b) c) + word c = word (add a b) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [word,add,sub]
  | cons x a ih =>
    cases b with
    | nil => simp at ab
    | cons y b =>
      cases c with
      | nil => simp at ac
      | cons z c =>
        have cz := hc z (by simp)
        have step := ih (b:=b) (c:=c) (by simpa using ab) (by simpa using ac)
          (fun t ht => hc t (List.mem_cons_of_mem _ ht))
        simp only [add,sub,List.zipWith_cons_cons,cons] at *
        unfold radix at *
        omega

theorem add_bound {a b : List Nat} (ha : good a) (hb : good b) :
    ∀ x ∈ add a b, x < radix := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x a ih =>
    cases b with
    | nil => simp [add]
    | cons y b =>
      simp only [add,List.zipWith_cons_cons,List.mem_cons]
      intro z hz
      rcases hz with rfl | hz
      · have hx := ha x (by simp)
        have hy := hb y (by simp)
        unfold base radix at *
        omega
      · exact ih (fun t ht => ha t (by simp [ht])) (b:=b)
          (fun t ht => hb t (by simp [ht])) _ hz

theorem checked {a b c : List Nat} (ha : good a) (hb : good b) (hc : good c)
    (ab : a.length = b.length) (ac : a.length = c.length) (n : a.length = 8) :
    let total := word a + bias 8 + word b
    total < 2^256 ∧ word c ≤ total ∧
      total - word c = word (sub (add a b) c) := by
  have h := mix_eq ab ac hc
  have e := add_eq ab
  have k := fits (add_bound ha hb)
  have len : (add a b).length = 8 := by simp [add,← ab,n]
  rw [len] at k
  rw [n] at e
  change word (add a b) < 2^256 at k
  dsimp only
  omega

theorem coordinate (old new parent : Nat) (h : old < base) :
    (parent + base + new - old) % base = (parent + new + (base-old)) % base := by
  congr 1
  omega

#print axioms checked
#print axioms coordinate
end BankMix
