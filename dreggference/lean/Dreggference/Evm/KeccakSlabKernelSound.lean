-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabProg
import Dreggference.Evm.KeccakSlabMul
import Dsig.Verifier.WordRowsSpec

/-!
# What the kernels of the constraint evaluation compute

Specifications over the memory of words (`KeccakSlabRun`) of the subroutines that the row weights use, and their proofs:
`mul_wp` (the product of `GF(2^192)`), `eqEval_wp` (`∏ (1 + a_k + b_k)`) and `eqFill_wp` (the table `c · eq(z, ·)`).
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.KeccakSlab Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero mulWord mulWord_lt mulWord_rep slotWord turn redLanes low01 low2 join)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append)
set_option autoImplicit false

/-! ## Reasoning about programs -/

/-- Words outside `D` are kept. -/
def Same (D : Nat → Prop) (μ ν : Mem) : Prop := ∀ i, ¬ D i → ν i = μ i

/-- Unfold `wp` and the conditions of expressions. -/
macro "unwp" : tactic => `(tactic| simp only [S.wp, S.block, S.when', S.unless', S.up, X.inc, X.adr, X.idx, X.ge, X.le, X.ne, X.xors, X.ok, and_true, true_and])

/-- Read a memory after writes to numbered words, and evaluate expressions over it. -/
macro "words" : tactic => `(tactic| simp only [X.ev, X.inc, X.adr, X.idx, X.xors, put, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, ite_true, ite_false, reduceCtorEq, OfNat.ofNat_ne_ofNat])

theorem Same.trans {D E : Nat → Prop} {μ ν ξ : Mem} (h : Same D μ ν) (g : Same E ν ξ) : Same (fun i => D i ∨ E i) μ ξ :=
  fun i hi => (g i fun e => hi (.inr e)).trans (h i fun e => hi (.inl e))
theorem Same.mono {D E : Nat → Prop} {μ ν : Mem} (h : Same D μ ν) (s : ∀ i, D i → E i) : Same E μ ν := fun i hi => h i fun d => hi (s i d)
theorem Same.refl (D : Nat → Prop) (μ : Mem) : Same D μ μ := fun _ _ => rfl

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

/-- A loop that runs `N` times. -/
theorem wp_for {c : X} {b : S} {Q : Mem → Prop} {μ : Mem} (N : Nat) (I : Nat → Mem → Prop) (h0 : I 0 μ)
    (hc : ∀ k ν, I k ν → k ≤ N ∧ c.ok data ν ∧ (c.ev data ν ≠ 0 ↔ k < N))
    (hb : ∀ k ν, (∀ i, ν i < 2 ^ 256) → k < N → I k ν → b.wp data Γ rank (I (k + 1)) ν) (hq : ∀ ν, I N ν → Q ν) : (S.loop c b).wp data Γ rank Q μ := by
  refine ⟨fun ν => ∃ k, I k ν, ⟨0, h0⟩, fun ν hν ⟨k, hk⟩ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc k ν hk
  refine ⟨h2, fun hn => ?_, fun hz => ?_⟩
  · exact b.wp_mono data Γ rank (fun ξ hξ => ⟨k + 1, hξ⟩) (hb k ν hν (h3.1 hn) hk)
  · have : k = N := by
      by_cases q : k < N
      · exact absurd hz (h3.2 q)
      · omega
    exact hq ν (this ▸ hk)

/-- The product at `rER`; the kernel's other words are lost. -/
def mulSpec : Spec where
  post μ ν := ν 130 = mulWord (μ 128) (μ 129) ∧ Same (fun i => 130 ≤ i ∧ i ≤ 137) μ ν

/-- `dst := a * b` for two elements. -/
theorem wp_mul {dst : Nat} {a b : X} {Q : Mem → Prop} {μ : Mem} {x y : F} (hΓ : Γ 1 = some mulSpec) (hd : dst < 2 ^ 64) (ha : a.ok data μ) (ea : a.ev data μ = rep x)
    (hb : ∀ v, b.ok data (put μ 128 v) ∧ b.ev data (put μ 128 v) = rep y)
    (h : ∀ ν, Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ i = dst) μ ν → ν dst = rep (mul x y) → Q ν) : (S.mulTo dst a b).wp data Γ rank Q μ := by
  refine ⟨by decide, ha, ?_⟩
  rw [ea]
  refine ⟨by decide, (hb _).1, mulSpec, hΓ, trivial, fun ν _ hν => ⟨hd, (by decide : (130 : Nat) < 2 ^ 64), h _ (fun i hi => ?_) ?_⟩⟩
  · rw [put_ne _ _ (fun e => hi (.inr e)), hν.2 i (fun e => hi (.inl ⟨by omega, e.2⟩)), (hb _).2, put_ne _ _ (fun e => hi (.inl (by simp only [R] at e; omega))), put_ne _ _ (fun e => hi (.inl (by simp only [R] at e; omega)))]
  · rw [put_same]
    show ν 130 = _
    rw [hν.1, (hb _).2, put_same, put_ne _ _ (by decide), put_same, mulWord_rep]
end

/-! ## The product -/

section
variable {fns : Array EvmFn} {ctx : Jaune.CallContext} {w : Jaune.World} {C : Prop}

/-- Straight-line code runs a list in parts. -/
theorem prun_cat {cd : Bytes} {r : List EvmStmt} {τ : PS} : ∀ (l : List EvmStmt) {σ : PS}, prun cd (seqList l) σ = some τ → prun cd (seqList (l ++ r)) σ = prun cd (seqList r) τ
  | [], _, h => by cases h; rfl
  | [s], σ, h => by
    have h : prun cd s σ = some τ := h
    cases r with
    | nil => exact h
    | cons x r => show (prun cd s σ).bind _ = _; rw [h]; rfl
  | s :: t :: l, σ, h => by
    have h : (prun cd s σ).bind (prun cd (seqList (t :: l))) = some τ := h
    show (prun cd s σ).bind (prun cd (seqList ((t :: l) ++ r))) = _
    cases e : prun cd s σ with
    | none => rw [e] at h; cases h
    | some σ' => rw [e] at h; exact prun_cat (t :: l) h

section
variable (cd : Bytes) (F : Nat → UInt8) (st : List Nat)

set_option maxRecDepth 100000 in
theorem set_run (x y : Nat) : prun cd (seqList setCode) (F, x :: y :: st) = some (F, slotWord x y :: st) := by rfl

theorem turn_run3 (u v w : Nat) : prun cd (seqList (turnCode 3 64 128)) (F, u :: v :: w :: st) = some (F, turn w 64 128 :: u :: v :: w :: st) := by rfl
theorem turn_run4 (u v w x : Nat) : prun cd (seqList (turnCode 4 128 64)) (F, u :: v :: w :: x :: st) = some (F, turn x 128 64 :: u :: v :: w :: x :: st) := by rfl

set_option maxRecDepth 100000 in
theorem red_run (t : Nat) : prun cd (seqList red2Code) (F, t :: st) = some (F, redLanes t :: st) := by rfl
end

set_option maxRecDepth 100000 in
/-- **`fExtMul` writes the product of the words at `rEA` and `rEB` at `rER`.** -/
theorem mul_run (cd : Bytes) (F : Nat → UInt8) : prun cd fExtMul.body (F, []) =
    some (ViewCall.upd F (32 * 130) (word (mulWord (val F (32 * 128)) (val F (32 * 129)))), []) := by
  unfold mulWord
  generalize ha : val F (32 * 128) = a
  generalize hb : val F (32 * 129) = b
  simp only [fExtMul, mulCode, List.append_assoc]
  refine (prun_cat _ (τ := (F, [a, b])) (by subst ha hb; rfl)).trans ?_
  refine (prun_cat _ (τ := (F, [a, b, a, b])) rfl).trans ?_
  refine (prun_cat _ (set_run ..)).trans ?_
  refine (prun_cat _ (turn_run3 ..)).trans ?_
  refine (prun_cat _ (turn_run3 ..)).trans ?_
  refine (prun_cat _ (set_run ..)).trans ?_
  refine (prun_cat _ (turn_run4 ..)).trans ?_
  refine (prun_cat _ (turn_run4 ..)).trans ?_
  refine (prun_cat _ (set_run ..)).trans ?_
  generalize slotWord a b = sc
  generalize slotWord (turn a 64 128) (turn b 64 128) = sa
  generalize slotWord (turn a 128 64) (turn b 128 64) = sb
  refine (prun_cat _ (τ := (F, [low2 sc sa sb, low01 sc sa sb, a, b])) rfl).trans ?_
  refine (prun_cat _ (red_run ..)).trans ?_
  refine (prun_cat _ (τ := (F, [low01 sc sa sb, redLanes (low2 sc sa sb), a, b])) rfl).trans ?_
  refine (prun_cat _ (red_run ..)).trans ?_
  exact (prun_cat _ (τ := (F, [join sc sa sb, a, b])) rfl).trans rfl

theorem mul_wp (data : Bytes) (Γ : Nat → Option Spec) (rank : Nat) (μ : Mem) : mulS.wp data Γ rank (mulSpec.post μ) μ :=
  ⟨fun F => ⟨_, mul_run data F, view_put _ _ (mulWord_lt _ _)⟩, put_same _ _ _, fun i hi => put_ne _ _ fun e => hi (by simp only [R] at e; omega)⟩
end

/-! ## Arrays and expressions over them -/

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

theorem wp_append : ∀ (l r : List S) (Q : Mem → Prop) (μ : Mem), (S.block (l ++ r)).wp data Γ rank Q μ ↔ (S.block l).wp data Γ rank ((S.block r).wp data Γ rank Q) μ
  | [], _, _, _ => Iff.rfl
  | [_], [], _, _ => Iff.rfl
  | [_], _ :: _, _, _ => Iff.rfl
  | a :: b :: l, r, Q, μ => by
    show a.wp data Γ rank ((S.block ((b :: l) ++ r)).wp data Γ rank Q) μ ↔ a.wp data Γ rank ((S.block (b :: l)).wp data Γ rank ((S.block r).wp data Γ rank Q)) μ
    have : (S.block ((b :: l) ++ r)).wp data Γ rank Q = (S.block (b :: l)).wp data Γ rank ((S.block r).wp data Γ rank Q) := funext fun ν => propext (wp_append (b :: l) r Q ν)
    rw [this]

/-- A block of statements that each take `I k` to `I (k + 1)`. -/
theorem wp_stages (I : Nat → Mem → Prop) (f : Nat → S) : ∀ (n m : Nat) (μ : Mem), (∀ k μ, m ≤ k → k < m + n → I k μ → (f k).wp data Γ rank (I (k + 1)) μ) →
    I m μ → (S.block ((List.range' m n).map f)).wp data Γ rank (I (m + n)) μ
  | 0, _, _, _, hi => hi
  | n + 1, m, μ, h, hi => by
    rw [List.range'_succ, List.map_cons, show f m :: (List.range' (m + 1) n).map f = [f m] ++ (List.range' (m + 1) n).map f from rfl, wp_append]
    refine (f m).wp_mono data Γ rank (fun ν hν => ?_) (h m μ (Nat.le_refl _) (by omega) hi)
    rw [show m + (n + 1) = m + 1 + n by omega]
    exact wp_stages I f n (m + 1) ν (fun k μ h1 h2 => h k μ (by omega) (by omega)) hν

/-- Words `p ..` hold the elements `z 0 .. z (n - 1)`. -/
def Arr (μ : Mem) (p n : Nat) (z : Nat → F) : Prop := ∀ i, i < n → μ (p + i) = rep (z i)

theorem Arr.same {D : Nat → Prop} {μ ν : Mem} {p n : Nat} {z : Nat → F} (h : Arr μ p n z) (s : Same D μ ν) (hd : ∀ i, i < n → ¬ D (p + i)) : Arr ν p n z :=
  fun i hi => (s _ (hd i hi)).trans (h i hi)

theorem adr_ev {μ : Mem} {b i : X} {p k : Nat} (hb : b.ev data μ = 32 * p) (hi : i.ev data μ = k) (h : p + k < 2 ^ 64) : (X.adr b i).ev data μ = 32 * (p + k) := by
  show (b.ev data μ + (i.ev data μ <<< (5 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = _
  rw [hb, hi, show 5 % 2 ^ 256 = 5 by decide, Nat.shiftLeft_eq]; omega

theorem idx_ev {μ : Mem} {b i : X} {p k : Nat} (hb : b.ev data μ = 32 * p) (hi : i.ev data μ = k) (h : p + k < 2 ^ 64) : (X.idx b i).ev data μ = μ (p + k) := by
  show μ ((X.adr b i).ev data μ / 32) = _
  rw [adr_ev hb hi h, Nat.mul_div_cancel_left _ (by decide)]

theorem idx_ok {μ : Mem} {b i : X} {p k : Nat} (ob : b.ok data μ) (oi : i.ok data μ) (hb : b.ev data μ = 32 * p) (hi : i.ev data μ = k) (h : p + k < 2 ^ 64) :
    (X.idx b i).ok data μ := by
  refine ⟨⟨ob, oi, trivial⟩, ?_⟩
  rw [adr_ev hb hi h]; omega

/-! ## Equality products and tables -/

/-- `∏_{k < n} (1 + a_k + b_k)`. -/
def eqq (a b : Nat → F) : Nat → F
  | 0 => one
  | n + 1 => mul (eqq a b n) (add one (add (a n) (b n)))

/-- `∏_{k < n}` of `z_k` where bit `k` of `x` is set, else `1 + z_k`. -/
def eqN (z : Nat → F) : Nat → Nat → F
  | 0, _ => one
  | n + 1, x => mul (eqN z n x) (if x.testBit n then z n else add one (z n))

theorem eqN_eqVec (z : Nat → F) (x : Nat) : ∀ n, eqVec ((List.range n).map z) x = eqN z n x
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, eqVec_append, eqN_eqVec z x n, List.length_map, List.length_range]
    simp only [List.map_cons, List.map_nil, eqVec, eqN, LawfulCommRing.mul_one, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem eqN_low (z : Nat → F) : ∀ (n m x : Nat), n ≤ m → eqN z n (2 ^ m + x) = eqN z n x
  | 0, _, _, _ => rfl
  | n + 1, m, x, h => by
    simp only [eqN]
    rw [eqN_low z n m x (by omega), Nat.testBit_two_pow_add_gt (by omega)]

def eqEvalSpec : Spec where
  pre μ := ∃ n p q, ∃ a b : Nat → F, μ 149 = n ∧ μ 150 = 32 * p ∧ μ 151 = 32 * q ∧ 192 ≤ p ∧ 192 ≤ q ∧ p + n < 2 ^ 60 ∧ q + n < 2 ^ 60 ∧ Arr μ p n a ∧ Arr μ q n b
  post μ ν := ∀ n p q, ∀ a b : Nat → F, μ 149 = n → μ 150 = 32 * p → μ 151 = 32 * q → Arr μ p n a → Arr μ q n b →
    ν 152 = rep (eqq a b n) ∧ Same (fun i => (128 ≤ i ∧ i ≤ 137) ∨ i = 152 ∨ i = 156) μ ν

theorem eqEval_wp (hΓ : Γ 1 = some mulSpec) {μ : Mem} (h : eqEvalSpec.pre μ) : eqEvalS.wp data Γ rank (eqEvalSpec.post μ) μ := by
  obtain ⟨n, p, q, a, b, hn, hp, hq, p1, q1, p2, q2, ha, hb⟩ := h
  let D : Nat → Prop := fun i => (128 ≤ i ∧ i ≤ 137) ∨ i = 152 ∨ i = 156
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  refine wp_for n (fun k ν => k ≤ n ∧ ν 156 = k ∧ ν 152 = rep (eqq a b k) ∧ Same D μ ν) ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, rfl, rfl, fun i hi => ?_⟩
    rw [put_ne _ _ (fun e => hi (.inr (.inr e))), put_ne _ _ (fun e => hi (.inr (.inl e)))]
  · intro k ν ⟨h1, h2, _, h4⟩
    refine ⟨h1, ⟨(by decide : (156 : Nat) < 2 ^ 64), (by decide : (149 : Nat) < 2 ^ 64)⟩, ?_⟩
    show (if ν 156 < ν 149 then 1 else 0) ≠ 0 ↔ _
    rw [h2, h4 149 (by simp [D]), hn]; split <;> simp_all
  · intro k ν hν hk ⟨h1, h2, h3, h4⟩
    have av := ha.same h4 (fun i _ => by simp only [D]; omega) k hk
    have bv := hb.same h4 (fun i _ => by simp only [D]; omega) k hk
    have e1 : (X.idx (.r (R 22)) (.r (R 28))).ev data (put ν 128 (ν 152)) = ν (p + k) := by
      rw [idx_ev (p := p) (k := k) ?_ ?_ (by omega), put_ne _ _ (by omega)]
      · show put ν 128 _ 150 = _; rw [put_ne _ _ (by decide), h4 150 (by simp [D]), hp]
      · show put ν 128 _ 156 = _; rw [put_ne _ _ (by decide), h2]
    have e2 : (X.idx (.r (R 23)) (.r (R 28))).ev data (put ν 128 (ν 152)) = ν (q + k) := by
      rw [idx_ev (p := q) (k := k) ?_ ?_ (by omega), put_ne _ _ (by omega)]
      · show put ν 128 _ 151 = _; rw [put_ne _ _ (by decide), h4 151 (by simp [D]), hq]
      · show put ν 128 _ 156 = _; rw [put_ne _ _ (by decide), h2]
    have o1 : (X.idx (.r (R 22)) (.r (R 28))).ok data (put ν 128 (ν 152)) := idx_ok (p := p) (k := k) (by show (150 : Nat) < _; decide) (by show (156 : Nat) < _; decide)
      (by show put ν 128 _ 150 = _; rw [put_ne _ _ (by decide), h4 150 (by simp [D]), hp]) (by show put ν 128 _ 156 = _; rw [put_ne _ _ (by decide), h2]) (by omega)
    have o2 : (X.idx (.r (R 23)) (.r (R 28))).ok data (put ν 128 (ν 152)) := idx_ok (p := q) (k := k) (by show (151 : Nat) < _; decide) (by show (156 : Nat) < _; decide)
      (by show put ν 128 _ 151 = _; rw [put_ne _ _ (by decide), h4 151 (by simp [D]), hq]) (by show put ν 128 _ 156 = _; rw [put_ne _ _ (by decide), h2]) (by omega)
    refine ⟨by decide, (by decide : (152 : Nat) < 2 ^ 64), by decide, ⟨trivial, o1, o2⟩, mulSpec, hΓ, trivial, fun ξ _ hξ => ?_⟩
    have v : (X.xors [.k 1, X.idx (.r (R 22)) (.r (R 28)), X.idx (.r (R 23)) (.r (R 28))]).ev data (put ν 128 (ν 152)) = rep (add one (add (a k) (b k))) := by
      show 1 % 2 ^ 256 ^^^ ((X.idx (.r (R 22)) (.r (R 28))).ev data _ ^^^ (X.idx (.r (R 23)) (.r (R 28))).ev data _) = _
      rw [e1, e2, av, bv, rep_add, rep_add, rep_one]
    refine ⟨by decide, (by decide : (130 : Nat) < 2 ^ 64), by decide, ⟨(by decide : (156 : Nat) < 2 ^ 64), trivial⟩, by omega, ?_, ?_, fun i hi => ?_⟩
    · show (put ξ 152 _ 156 + 1 % 2 ^ 256) % 2 ^ 256 = _
      rw [put_ne _ _ (by decide), hξ.2 156 (by omega), put_ne _ _ (by decide), put_ne _ _ (by decide), h2]; omega
    · rw [put_ne _ _ (by decide), put_same]
      show ξ 130 = _
      rw [hξ.1, put_ne _ _ (by decide), put_same]
      show mulWord (ν 152) (put _ 129 _ 129) = _
      rw [put_same, h3]
      show mulWord _ ((X.xors [.k 1, X.idx (.r (R 22)) (.r (R 28)), X.idx (.r (R 23)) (.r (R 28))]).ev data (put ν 128 (ν 152))) = _
      rw [v, mulWord_rep]; rfl
    · have hi' : ¬ ((128 ≤ i ∧ i ≤ 137) ∨ i = 152 ∨ i = 156) := hi
      rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega), hξ.2 i (by omega), put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega), h4 i hi]
  · intro ν ⟨_, _, h3, h4⟩ n' p' q' a' b' g1 g2 g3 g4 g5
    obtain rfl : n' = n := g1.symm.trans hn
    obtain rfl : p' = p := by omega
    obtain rfl : q' = q := by omega
    refine ⟨?_, h4⟩
    rw [h3]; congr 1
    have ext : ∀ k, k ≤ n' → eqq a b k = eqq a' b' k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have e1 := Mul.rep_inj ((ha k (by omega)).symm.trans (g4 k (by omega)))
        have e2 := Mul.rep_inj ((hb k (by omega)).symm.trans (g5 k (by omega)))
        simp only [eqq]; rw [ih (by omega), e1, e2]
    exact ext n' (Nat.le_refl _)
/-- The table's request: `n` coordinates at word `s`, the table at word `d`, its scale `c`. -/
structure FillArgs (μ : Mem) (n s d : Nat) (z : Nat → F) (c : F) : Prop where
  hn : μ 149 = n
  hd : μ 147 = 32 * d
  hs : μ 148 = 32 * s
  hc : μ 152 = rep c
  arr : Arr μ s n z
  big : 192 ≤ d ∧ 192 ≤ s ∧ s + n < 2 ^ 58 ∧ d + 2 ^ n < 2 ^ 58
  apart : s + n ≤ d ∨ d + 2 ^ n ≤ s

def fillD (d n : Nat) (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (156 ≤ i ∧ i ≤ 158) ∨ (d ≤ i ∧ i < d + 2 ^ n)

def eqFillSpec : Spec where
  pre μ := ∃ n s d z c, FillArgs μ n s d z c
  post μ ν := ∀ n s d z c, FillArgs μ n s d z c → (∀ x, x < 2 ^ n → ν (d + x) = rep (mul c (eqN z n x))) ∧ Same (fillD d n) μ ν

theorem split_lo (c o z : F) : add (mul c o) (mul (mul c o) z) = mul c (mul o (add one z)) := by
  rw [← LawfulCommRing.mul_assoc, LawfulCommRing.left_distrib, LawfulCommRing.mul_one]

theorem eqFill_wp (hΓ : Γ 1 = some mulSpec) {μ : Mem} (h : eqFillSpec.pre μ) : eqFillS.wp data Γ rank (eqFillSpec.post μ) μ := by
  obtain ⟨n, s, d, z, c, hn, hd, hs, hc, arr, ⟨d1, s1, s2, d2⟩, ap⟩ := h
  have dd : (X.r (R 19)).ev data μ = 32 * d := hd
  let D := fillD d n
  refine ⟨(by decide : (147 : Nat) < 2 ^ 64), (by decide : (152 : Nat) < 2 ^ 64), by rw [dd]; omega, by decide, trivial, ?_⟩
  rw [dd, Nat.mul_div_cancel_left _ (by decide)]
  refine wp_for n (fun k ν => k ≤ n ∧ ν 156 = k ∧ (∀ x, x < 2 ^ k → ν (d + x) = rep (mul c (eqN z k x))) ∧ Same D μ ν) ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, rfl, fun x hx => ?_, fun i hi => ?_⟩
    · obtain rfl : x = 0 := by simpa using hx
      show put (put μ d (μ 152)) 156 _ (d + 0) = _
      rw [put_ne _ _ (by omega), Nat.add_zero, put_same, hc, eqN, LawfulCommRing.mul_one]
    · have hi' : ¬ ((128 ≤ i ∧ i ≤ 137) ∨ (156 ≤ i ∧ i ≤ 158) ∨ (d ≤ i ∧ i < d + 2 ^ n)) := hi
      have := Nat.two_pow_pos n
      rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by omega)]
  · intro k ν ⟨h1, h2, _, h4⟩
    refine ⟨h1, ⟨(by decide : (156 : Nat) < 2 ^ 64), (by decide : (149 : Nat) < 2 ^ 64)⟩, ?_⟩
    show (if ν 156 < ν 149 then 1 else 0) ≠ 0 ↔ _
    rw [h2, h4 149 (by simp only [D, fillD]; omega), hn]; split <;> simp_all
  · intro k ν hν hk ⟨h1, h2, h3, h4⟩
    have pk : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have kd : ∀ i, i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 152 → ν i = μ i := fun i hi => h4 i (by simp only [D, fillD]; omega)
    have zv : ν (s + k) = rep (z k) := (arr.same h4 (fun i hi => by simp only [D, fillD]; omega)) k hk
    have e0 : (X.idx (.r (R 20)) (.r (R 28))).ev data ν = rep (z k) := by
      rw [idx_ev (data := data) (μ := ν) (b := .r (R 20)) (i := .r (R 28)) (p := s) (k := k) ((kd 148 (by simp)).trans hs) h2 (by omega), zv]
    have k64 : k < 2 ^ 64 := by omega
    refine ⟨by decide, idx_ok (p := s) (k := k) (by show (148 : Nat) < _; decide) (by show (156 : Nat) < _; decide) ((kd 148 (by simp)).trans hs) h2 (by omega), ?_⟩
    rw [e0]
    refine ⟨by decide, ⟨trivial, (by decide : (156 : Nat) < 2 ^ 64)⟩, by decide, trivial, ?_⟩
    have half : (X.shl (.k 1) (.r (R 28))).ev data (put ν (R 1) (rep (z k))) = 2 ^ k := by
      show ((1 % 2 ^ 256) <<< put ν 129 _ 156) % 2 ^ 256 = _
      rw [put_ne _ _ (by decide), h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    rw [half]
    let In : Nat → Mem → Prop := fun j ξ => j ≤ 2 ^ k ∧ ξ 157 = j ∧ ξ 158 = 2 ^ k ∧ ξ 129 = rep (z k) ∧ ξ 156 = k ∧
      (∀ x, x < j → ξ (d + x) = rep (mul c (eqN z (k + 1) x))) ∧ (∀ x, j ≤ x → x < 2 ^ k → ξ (d + x) = rep (mul c (eqN z k x))) ∧
      (∀ x, x < j → ξ (d + (2 ^ k + x)) = rep (mul c (eqN z (k + 1) (2 ^ k + x)))) ∧ Same D μ ξ
    have inner := wp_for (data := data) (Γ := Γ) (rank := rank) (c := .lt (.r (R 29)) (.r (R 30))) (b := .block [
      .set (R 0) (X.idx (.r (R 19)) (.r (R 29))), .call 1,
      .store (X.adr (.r (R 19)) (.add (.r (R 29)) (.r (R 30)))) (.r (R 2)),
      .store (X.adr (.r (R 19)) (.r (R 29))) (.xor (.r (R 0)) (.r (R 2))), S.up (R 29)])
      (Q := (S.up (R 28)).wp data Γ rank fun ν => k + 1 ≤ n ∧ ν 156 = k + 1 ∧ (∀ x, x < 2 ^ (k + 1) → ν (d + x) = rep (mul c (eqN z (k + 1) x))) ∧ Same D μ ν)
      (μ := put (put (put ν (R 1) (rep (z k))) (R 30) (2 ^ k)) (R 29) (0 % 2 ^ 256)) (2 ^ k) In ?_ ?_ ?_ ?_
    · exact inner
    · have r : ∀ i, 192 ≤ i → put (put (put ν (R 1) (rep (z k))) (R 30) (2 ^ k)) (R 29) (0 % 2 ^ 256) i = ν i := fun i hi => by
        rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega)]
      refine ⟨Nat.zero_le _, rfl, rfl, rfl, h2, fun x hx => absurd hx (Nat.not_lt_zero _), fun x _ hx => ?_, fun x hx => absurd hx (Nat.not_lt_zero _), fun i hi => ?_⟩
      · rw [r _ (by omega)]; exact h3 x hx
      · have hi' : ¬ ((128 ≤ i ∧ i ≤ 137) ∨ (156 ≤ i ∧ i ≤ 158) ∨ (d ≤ i ∧ i < d + 2 ^ n)) := hi
        rw [put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega), put_ne _ _ (by simp only [R]; omega)]; exact h4 i hi
    · intro j ξ ⟨g1, g2, g3, _⟩
      refine ⟨g1, ⟨(by decide : (157 : Nat) < 2 ^ 64), (by decide : (158 : Nat) < 2 ^ 64)⟩, ?_⟩
      show (if ξ 157 < ξ 158 then 1 else 0) ≠ 0 ↔ _
      rw [g2, g3]; split <;> simp_all
    · intro j ξ hξ hj ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      have a19 : ξ 147 = 32 * d := (g9 147 (by simp only [D, fillD]; omega)).trans hd
      have old := g7 j (Nat.le_refl _) hj
      have e1 : (X.idx (.r (R 19)) (.r (R 29))).ev data ξ = rep (mul c (eqN z k j)) := by rw [idx_ev (data := data) (μ := ξ) (b := .r (R 19)) (i := .r (R 29)) (p := d) (k := j) a19 g2 (by omega), old]
      refine ⟨by decide, idx_ok (p := d) (k := j) (by show (147 : Nat) < _; decide) (by show (157 : Nat) < _; decide) a19 g2 (by omega), ?_⟩
      rw [e1]
      refine ⟨mulSpec, hΓ, trivial, fun ζ _ hζ => ?_⟩
      have z130 : ζ 130 = rep (mul (mul c (eqN z k j)) (z k)) := by
        rw [hζ.1, put_same, put_ne _ _ (by decide), g4, mulWord_rep]
      have zk : ∀ i, 138 ≤ i → ζ i = ξ i := fun i hi => by rw [hζ.2 i (by omega), put_ne _ _ (by simp only [R]; omega)]
      have z128 : ζ 128 = rep (mul c (eqN z k j)) := by rw [hζ.2 128 (by omega), put_same]
      have hsum : (X.add (.r (R 29)) (.r (R 30))).ev data ζ = 2 ^ k + j := by
        show (ζ 157 + ζ 158) % 2 ^ 256 = _
        rw [zk _ (by decide), zk _ (by decide), g2, g3]; omega
      have ea := adr_ev (data := data) (μ := ζ) (b := .r (R 19)) (i := .add (.r (R 29)) (.r (R 30))) (p := d) (k := 2 ^ k + j) ((zk 147 (by decide)).trans a19) hsum (by omega)
      refine ⟨⟨(by decide : (147 : Nat) < 2 ^ 64), ⟨(by decide : (157 : Nat) < 2 ^ 64), (by decide : (158 : Nat) < 2 ^ 64)⟩, trivial⟩, (by decide : (130 : Nat) < 2 ^ 64), by rw [ea]; omega, ?_⟩
      rw [ea, Nat.mul_div_cancel_left _ (by decide)]
      show S.wp data Γ rank _ _ (put ζ (d + (2 ^ k + j)) (ζ 130))
      let ζ1 := put ζ (d + (2 ^ k + j)) (ζ 130)
      have k1 : ∀ i, i ≠ d + (2 ^ k + j) → ζ1 i = ζ i := fun i hi => put_ne _ _ hi
      have eb := adr_ev (data := data) (μ := ζ1) (b := .r (R 19)) (i := .r (R 29)) (p := d) (k := j) ((k1 147 (by omega)).trans ((zk 147 (by decide)).trans a19))
        ((k1 157 (by omega)).trans ((zk 157 (by decide)).trans g2)) (by omega)
      refine ⟨⟨(by decide : (147 : Nat) < 2 ^ 64), (by decide : (157 : Nat) < 2 ^ 64), trivial⟩, ⟨(by decide : (128 : Nat) < 2 ^ 64), (by decide : (130 : Nat) < 2 ^ 64)⟩, by rw [eb]; omega, ?_⟩
      rw [eb, Nat.mul_div_cancel_left _ (by decide)]
      have vx : (X.xor (.r (R 0)) (.r (R 2))).ev data ζ1 = rep (mul c (eqN z (k + 1) j)) := by
        show ζ1 128 ^^^ ζ1 130 = _
        rw [k1 _ (by omega), k1 _ (by omega), z128, z130, ← rep_add, split_lo]
        simp only [eqN, Nat.testBit_lt_two_pow hj, Bool.false_eq_true, ite_false]
      rw [vx]
      let ζ2 := put ζ1 (d + j) (rep (mul c (eqN z (k + 1) j)))
      have fin : ∀ i, i ≠ 157 → i ≠ d + (2 ^ k + j) → i ≠ d + j → 138 ≤ i → put ζ2 157 (j + 1) i = ξ i := fun i a b e f => by
        rw [put_ne _ _ a, show ζ2 i = ζ1 i from put_ne _ _ e, k1 _ b, zk _ f]
      have v157 : (X.inc (R 29)).ev data ζ2 = j + 1 := by
        show (ζ2 157 + 1 % 2 ^ 256) % 2 ^ 256 = _
        rw [show ζ2 157 = ζ1 157 from put_ne _ _ (by omega), k1 _ (by omega), zk _ (by decide), g2]; omega
      refine ⟨by decide, ⟨(by decide : (157 : Nat) < 2 ^ 64), trivial⟩, ?_⟩
      rw [v157]
      show In (j + 1) (put ζ2 157 (j + 1))
      refine ⟨hj, put_same _ _ _, by rw [fin _ (by decide) (by omega) (by omega) (by decide)]; exact g3, ?_, by rw [fin _ (by decide) (by omega) (by omega) (by decide)]; exact g5,
        fun x hx => ?_, fun x hx1 hx2 => ?_, fun x hx => ?_, fun i hi => ?_⟩
      · rw [put_ne _ _ (by decide), show ζ2 129 = ζ1 129 from put_ne _ _ (by omega), k1 _ (by omega), hζ.2 129 (by omega), put_ne _ _ (by decide), g4]
      · by_cases q : x = j
        · subst q; rw [put_ne _ _ (by omega)]; exact put_same _ _ _
        · rw [fin _ (by omega) (by omega) (by omega) (by omega)]; exact g6 x (by omega)
      · rw [fin _ (by omega) (by omega) (by omega) (by omega)]; exact g7 x (by omega) hx2
      · by_cases q : x = j
        · subst q
          rw [put_ne _ _ (by omega), show ζ2 (d + (2 ^ k + x)) = ζ1 (d + (2 ^ k + x)) from put_ne _ _ (by omega), show ζ1 (d + (2 ^ k + x)) = ζ 130 from put_same _ _ _, z130]
          simp only [eqN, eqN_low z k k x (Nat.le_refl _), show (2 ^ k + x).testBit k = true by
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl, ite_true, LawfulCommRing.mul_assoc]
        · rw [fin _ (by omega) (by omega) (by omega) (by omega)]; exact g8 x (by omega)
      · have hi' : ¬ ((128 ≤ i ∧ i ≤ 137) ∨ (156 ≤ i ∧ i ≤ 158) ∨ (d ≤ i ∧ i < d + 2 ^ n)) := hi
        by_cases q : 138 ≤ i
        · rw [fin _ (by omega) (by omega) (by omega) q]; exact g9 i hi
        · rw [put_ne _ _ (by omega), show ζ2 i = ζ1 i from put_ne _ _ (by omega), k1 _ (by omega), hζ.2 i (by omega), put_ne _ _ (by simp only [R]; omega)]; exact g9 i hi
    · intro ξ ⟨_, _, _, _, g5, g6, _, g8, g9⟩
      refine ⟨by decide, ⟨(by decide : (156 : Nat) < 2 ^ 64), trivial⟩, hk, ?_, fun x hx => ?_, fun i hi => ?_⟩
      · show put ξ 156 ((ξ 156 + 1 % 2 ^ 256) % 2 ^ 256) 156 = _
        rw [put_same, g5]; omega
      · rw [put_ne _ _ (by simp only [R]; omega)]
        by_cases q : x < 2 ^ k
        · exact g6 x q
        · have := g8 (x - 2 ^ k) (by omega)
          rwa [show 2 ^ k + (x - 2 ^ k) = x by omega] at this
      · have hi' : ¬ ((128 ≤ i ∧ i ≤ 137) ∨ (156 ≤ i ∧ i ≤ 158) ∨ (d ≤ i ∧ i < d + 2 ^ n)) := hi
        rw [put_ne _ _ (by simp only [R]; omega)]; exact g9 i hi
  · intro ν ⟨_, _, h3, h4⟩ n' s' d' z' c' g
    obtain rfl : n' = n := g.hn.symm.trans hn
    obtain rfl : s' = s := by have := g.hs; omega
    obtain rfl : d' = d := by have := g.hd; omega
    refine ⟨fun x hx => ?_, h4⟩
    rw [h3 x hx, Mul.rep_inj (g.hc.symm.trans hc)]
    congr 2
    have ext : ∀ k, k ≤ n' → eqN z k x = eqN z' k x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; simp only [eqN]; rw [ih (by omega), Mul.rep_inj ((arr k (by omega)).symm.trans (g.arr k (by omega)))]
    exact ext n' (Nat.le_refl _)
end

#assert_std_axioms mul_run mul_wp eqEval_wp eqFill_wp eqN_eqVec

end Dreggference.Evm.KeccakSlab.Run
