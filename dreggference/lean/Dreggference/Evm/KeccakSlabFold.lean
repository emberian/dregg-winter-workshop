-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabWeights
import Dreggference.Evm.KeccakSlabBits

/-!
# `fFold` and `fConst`

`fold_wp`: `fFold` takes the buckets to `scale · ∏_j (1 + r_i[j'] + ρ_w[j'']) · ∑_op (A_op + γ B_op + γ² C_op) · bil op`, the
product over the copies' index bits. `const_wp`: `fConst` fills the tables of `eq(r_i, ·)` over the high and the low variables of
one copy's rows, whose product is a row's weight (`eqN_split`), and adds to the running target the rows' constants,
`scale · ∑_i eq(r_i, i) (c_A + γ c_B + γ² c_C)`, each side's constant read as the sum of `eq(r_j, ·)` over its bits. A row whose
24 bytes of constants are zero is passed over: its constants are zero (`constAt_zero`).
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Jaune Dreggference.Evm Dreggference.Evm.KeccakSlab
open Dreggference.Evm.KeccakSlab.Mul (rep rep_lt rep_add rep_one rep_zero rep_inj)
open Dreggference.Evm.KeccakSlab.Binding (range range_length wordAt' wordAt_lt)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.P3GateField (F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
set_option autoImplicit false

section
variable {data : Bytes} {Γ : Nat → Option Spec} {rank : Nat}

/-! ## The fold -/

theorem or_ne {a b : Nat} : a ||| b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Ne, Nat.or_eq_zero_iff]; omega

/-- A bucket's op and the sides' sums for it. -/
def comb (γ γ2 : F) (B : Nat → F) (op : Nat) : F := add (B op) (add (mul γ (B (op + 512))) (mul γ2 (B (op + 1024))))
def opTerm (γ γ2 : F) (B : Nat → F) (r ρ : Nat → F) (op : Nat) : F := mul (comb γ γ2 B op) (bil (opOf (op / 64) (op % 64)) r ρ)

structure FoldArgs (bk rv k cv : Nat) (γ γ2 scale : F) (B r ρ rI ρW : Nat → F) (μ : Mem) : Prop where
  gamma : μ 389 = rep γ
  gamma2 : μ 657 = rep γ2
  sc : μ 176 = rep scale
  base : μ 191 = 32 * bk
  sums : ∀ s, s < 1536 → μ (bk + s) = rep (B s)
  canon : ∀ s, s < 1536 → B s ≠ zero → Canon (s % 512 / 64) (s % 64)
  points : Points μ r ρ
  rows : μ 391 = rv
  copies : μ 720 = k
  words : μ 721 = cv
  ptI : Arr μ 606 rv rI
  ptW : Arr μ 630 (cv + k) ρW
  small : k ≤ rv ∧ rv ≤ 14 ∧ cv + k ≤ 14 ∧ 4096 ≤ bk ∧ bk < 2 ^ 40

def foldD (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (149 ≤ i ∧ i ≤ 152) ∨ i = 156 ∨ (173 ≤ i ∧ i ≤ 175) ∨ i = 181 ∨ i = 659 ∨ (669 ≤ i ∧ i ≤ 670) ∨ (674 ≤ i ∧ i ≤ 677) ∨ i = 684 ∨ (705 ≤ i ∧ i ≤ 707) ∨ (709 ≤ i ∧ i ≤ 717)

/-- The factor of the copies. -/
def copiesF (rv k cv : Nat) (rI ρW : Nat → F) : F := eqq (fun j => rI (rv - k + j)) (fun j => ρW (cv + j)) k

def foldSpec (bk rv k cv : Nat) (γ γ2 scale : F) (B r ρ rI ρW : Nat → F) : Spec where
  pre μ := FoldArgs bk rv k cv γ γ2 scale B r ρ rI ρW μ
  post μ ν := ν 684 = rep (mul (mul scale (copiesF rv k cv rI ρW)) (sumTo (opTerm γ γ2 B r ρ) 512)) ∧ Same foldD μ ν

theorem FoldArgs.same {bk rv k cv : Nat} {γ γ2 scale : F} {B r ρ rI ρW : Nat → F} {μ ν : Mem} (h : FoldArgs bk rv k cv γ γ2 scale B r ρ rI ρW μ) (s : Same foldD μ ν) :
    FoldArgs bk rv k cv γ γ2 scale B r ρ rI ρW ν := by
  have sm := h.small
  have f : ∀ i, i = 389 ∨ i = 657 ∨ i = 176 ∨ i = 191 ∨ i = 391 ∨ i = 720 ∨ i = 721 → ν i = μ i := fun i hi => s i (by simp only [foldD]; omega)
  exact ⟨(f _ (by simp)).trans h.gamma, (f _ (by simp)).trans h.gamma2, (f _ (by simp)).trans h.sc, (f _ (by simp)).trans h.base, fun x hx => (s _ (by simp only [foldD]; omega)).trans (h.sums x hx), h.canon,
    ⟨h.points.pr.same s fun i hi => by simp only [foldD]; omega, h.points.pρ.same s fun i hi => by simp only [foldD]; omega, h.points.tr.same s fun i hi => by simp only [foldD]; omega,
      h.points.tρ.same s fun i hi => by simp only [foldD]; omega⟩, (f _ (by simp)).trans h.rows, (f _ (by simp)).trans h.copies, (f _ (by simp)).trans h.words,
    h.ptI.same s fun i hi => by simp only [foldD]; omega, h.ptW.same s fun i hi => by simp only [foldD]; omega, sm⟩

theorem Same.step {D E : Nat → Prop} {μ ν ξ : Mem} (h : Same D μ ν) (g : Same E ν ξ) (s : ∀ i, E i → D i) : Same D μ ξ := fun i hi => (g i fun e => hi (s i e)).trans (h i hi)

theorem foldOp_wp {bk rv k cv : Nat} {γ γ2 scale : F} {B r ρ rI ρW : Nat → F} {μ ν : Mem} {op : Nat} (h1 : Γ 1 = some mulSpec) (hs : Γ fnShiftBil = some shiftSpec)
    (h : FoldArgs bk rv k cv γ γ2 scale B r ρ rI ρW μ) (hop : op < 512) (s : Same foldD μ ν) (i : ν 181 = op) (acc : ν 659 = rep (sumTo (opTerm γ γ2 B r ρ) op)) :
    foldOpS.wp data Γ rank (fun ξ => op + 1 ≤ 512 ∧ ξ 181 = op + 1 ∧ ξ 659 = rep (sumTo (opTerm γ γ2 B r ρ) (op + 1)) ∧ Same foldD μ ξ) ν := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have hν := h.same s
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.small
  have d : ∀ {i}, (173 ≤ i ∧ i ≤ 175) ∨ i = 181 ∨ i = 659 ∨ (669 ≤ i ∧ i ≤ 670) ∨ i = 705 ∨ i = 706 ∨ i = 707 → foldD i := fun h => by simp only [foldD]; omega
  -- the three buckets
  have a0 : ∀ ξ : Mem, ξ 191 = 32 * bk → ξ 181 = op → (X.idx (.r (R 63)) (.r (R 53))).ok data ξ ∧ (X.idx (.r (R 63)) (.r (R 53))).ev data ξ = ξ (bk + op) := fun ξ a b =>
    ⟨idx_ok (data := data) (μ := ξ) (b := .r (R 63)) (i := .r (R 53)) (p := bk) (k := op) (o 191 (by decide)) (o 181 (by decide)) a b (by omega),
      idx_ev (data := data) (μ := ξ) (b := .r (R 63)) (i := .r (R 53)) (p := bk) (k := op) a b (by omega)⟩
  have a1 : ∀ (ξ : Mem) (c : Nat), c ≤ 1024 → ξ 191 = 32 * bk → ξ 181 = op → (X.idx (.r (R 63)) (.add (.r (R 53)) (.k c))).ok data ξ ∧ (X.idx (.r (R 63)) (.add (.r (R 53)) (.k c))).ev data ξ = ξ (bk + (op + c)) := fun ξ c hc a b => by
    have e : (X.add (.r (R 53)) (.k c)).ev data ξ = op + c := by show (ξ 181 + c % 2 ^ 256) % 2 ^ 256 = _; rw [b]; omega
    exact ⟨idx_ok (data := data) (μ := ξ) (b := .r (R 63)) (p := bk) (k := op + c) (o 191 (by decide)) ⟨o 181 (by decide), trivial⟩ a e (by omega), idx_ev (data := data) (μ := ξ) (b := .r (R 63)) (p := bk) (k := op + c) a e (by omega)⟩
  refine ⟨by decide, (a0 ν hν.base i).1, ?_⟩
  rw [(a0 ν hν.base i).2, hν.sums op (by omega)]
  let ν1 := put ν 173 (rep (B op))
  have q1 := a1 ν1 512 (by decide) ((put_ne _ _ (by decide)).trans hν.base) ((put_ne _ _ (by decide)).trans i)
  refine ⟨by decide, q1.1, ?_⟩
  rw [show put ν (R 45) (rep (B op)) = ν1 from rfl, q1.2, show ν1 (bk + (op + 512)) = _ from (put_ne _ _ (by omega)).trans (hν.sums (op + 512) (by omega))]
  let ν2 := put ν1 174 (rep (B (op + 512)))
  have q2 := a1 ν2 1024 (by decide) ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans hν.base)) ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans i))
  refine ⟨by decide, q2.1, ?_⟩
  rw [show put ν1 (R 46) (rep (B (op + 512))) = ν2 from rfl, q2.2, show ν2 (bk + (op + 1024)) = _ from (put_ne _ _ (by omega)).trans ((put_ne _ _ (by omega)).trans (hν.sums (op + 1024) (by omega)))]
  let ν3 := put ν2 175 (rep (B (op + 1024)))
  have s3' : Same foldD μ ν3 := ((s.put (d (by decide))).put (d (by decide))).put (d (by decide))
  have k3 : ∀ j, ¬ (173 ≤ j ∧ j ≤ 175) → ν3 j = ν j := fun j hj => (put_ne _ _ (by omega)).trans ((put_ne _ _ (by omega)).trans (put_ne _ _ (by omega)))
  have b0 : ν3 173 = rep (B op) := (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
  have b1 : ν3 174 = rep (B (op + 512)) := (put_ne _ _ (by decide)).trans (put_same _ _ _)
  have b2 : ν3 175 = rep (B (op + 1024)) := put_same _ _ _
  have fin : ∀ ξ, Same foldD μ ξ → ξ 181 = op → ξ 659 = rep (sumTo (opTerm γ γ2 B r ρ) (op + 1)) →
      (S.up (R 53)).wp data Γ rank (fun ξ => op + 1 ≤ 512 ∧ ξ 181 = op + 1 ∧ ξ 659 = rep (sumTo (opTerm γ γ2 B r ρ) (op + 1)) ∧ Same foldD μ ξ) ξ := fun ξ a b c =>
    ⟨by decide, ⟨o 181 (by decide), trivial⟩, hop, by rw [put_same]; show (ξ 181 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [b]; omega, by rw [put_ne _ _ (by decide)]; exact c, a.put (d (by decide))⟩
  refine ⟨⟨o 173 (by decide), o 174 (by decide), o 175 (by decide)⟩, fun hn => ?_, fun hz => ?_⟩
  · -- one of them is not zero
    have hc : Canon (op / 64) (op % 64) := by
      have hn : ν3 173 ||| (ν3 174 ||| ν3 175) ≠ 0 := hn
      rw [b0, b1, b2, or_ne, or_ne] at hn
      have nz : ∀ x : F, rep x ≠ 0 → x ≠ zero := fun x h e => h (by rw [e]; rfl)
      rcases hn with h | h | h
      · have := hν.canon op (by omega) (nz _ h); rwa [Nat.mod_eq_of_lt hop] at this
      · have := hν.canon (op + 512) (by omega) (nz _ h); rwa [show (op + 512) % 512 = op by omega, show (op + 512) % 64 = op % 64 by omega] at this
      · have := hν.canon (op + 1024) (by omega) (nz _ h); rwa [show (op + 1024) % 512 = op by omega, show (op + 1024) % 64 = op % 64 by omega] at this
    have h3 := h.same s3'
    refine wp_mul h1 (by decide) (o 389 (by decide)) h3.gamma (fun v => ⟨o 174 (by decide), (put_ne _ _ (by decide)).trans b1⟩) fun ν4 g4 r4 => ?_
    have e4 : ∀ i, ((128 ≤ i ∧ i ≤ 137) ∨ i = Fr 49) → foldD i := fun i hi => by simp only [foldD, Fr] at *; omega
    have s4' := s3'.step g4 e4
    have h4 := h.same s4'
    refine wp_mul h1 (by decide) (o 657 (by decide)) h4.gamma2 (fun v => ⟨o 175 (by decide), (put_ne _ _ (by decide)).trans ((g4 175 (by decide)).trans b2)⟩) fun ν5 g5 r5 => ?_
    have s5' := s4'.step g5 (fun i hi => by simp only [foldD, Fr] at *; omega)
    refine ⟨by decide, ⟨o 173 (by decide), o 705 (by decide), o 706 (by decide)⟩, ?_⟩
    have vc : (X.xors [.r (R 45), .r (Fr 49), .r (Fr 50)]).ev data ν5 = rep (comb γ γ2 B op) := by
      show ν5 173 ^^^ (ν5 705 ^^^ ν5 706) = _
      rw [(g5 173 (by decide)).trans ((g4 173 (by decide)).trans b0), (g5 705 (by decide)).trans r4, r5, ← rep_add, ← rep_add]; rfl
    rw [vc]
    have i5 : ν5 181 = op := (g5 181 (by decide)).trans ((g4 181 (by decide)).trans ((k3 181 (by omega)).trans i))
    have a5 : ν5 659 = rep (sumTo (opTerm γ γ2 B r ρ) op) := (g5 659 (by decide)).trans ((g4 659 (by decide)).trans ((k3 659 (by omega)).trans acc))
    let ν6 := put ν5 707 (rep (comb γ γ2 B op))
    refine ⟨by decide, ⟨o 181 (by decide), trivial⟩, ?_⟩
    have vt : (X.shr (.r (R 53)) (.k 6)).ev data ν6 = op / 64 := by show ν6 181 >>> (6 % 2 ^ 256) = _; rw [show ν6 181 = op from (put_ne _ _ (by decide)).trans i5, show 6 % 2 ^ 256 = 6 by decide, Nat.shiftRight_eq_div_pow]
    rw [show put ν5 (Fr 51) (rep (comb γ γ2 B op)) = ν6 from rfl, vt]
    let ν7 := put ν6 669 (op / 64)
    refine ⟨by decide, ⟨o 181 (by decide), trivial⟩, ?_⟩
    have va : (X.and (.r (R 53)) (.k 63)).ev data ν7 = op % 64 := by
      show ν7 181 &&& 63 = _; rw [show ν7 181 = op from (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans i5)]; exact Nat.and_two_pow_sub_one_eq_mod op 6
    rw [show put ν6 (Fr 13) (op / 64) = ν7 from rfl, va]
    let ν8 := put ν7 670 (op % 64)
    have s8 : Same foldD μ ν8 := ((s5'.put (d (by decide))).put (d (by decide))).put (d (by decide))
    have t8 : ν8 669 = op / 64 := (put_ne _ _ (by decide)).trans (put_same _ _ _)
    have u8' : ν8 670 = op % 64 := put_same _ _ _
    have h8 := h.same s8
    refine ⟨shiftSpec, hs, ⟨by rw [show put ν7 (Fr 14) (op % 64) = ν8 from rfl, t8, u8']; exact hc, r, ρ, h8.points⟩, fun ν9 _ h9 => ?_⟩
    obtain ⟨r9, g9⟩ := h9 r ρ h8.points
    rw [show put ν7 (Fr 14) (op % 64) = ν8 from rfl] at r9 g9
    rw [t8, u8'] at r9
    have s9 := s8.step g9 (fun i hi => by simp only [foldD, shiftD] at *; omega)
    have c9 : ν9 707 = rep (comb γ γ2 B op) := (g9 707 (by simp only [shiftD]; omega)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _)))
    have i9 : ν9 181 = op := (g9 181 (by simp only [shiftD]; omega)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans i5)))
    have a9 : ν9 659 = rep (sumTo (opTerm γ γ2 B r ρ) op) := (g9 659 (by simp only [shiftD]; omega)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans a5)))
    refine wp_mul h1 (by decide) (o 707 (by decide)) c9 (fun v => ⟨o 674 (by decide), (put_ne _ _ (by decide)).trans r9⟩) fun ν10 g10 r10 => ?_
    have s10 := s9.step g10 (fun i hi => by simp only [foldD, Fr] at *; omega)
    refine ⟨by decide, ⟨o 659 (by decide), o 705 (by decide)⟩, ?_⟩
    refine fin _ (s10.put (d (by decide))) ((put_ne _ _ (by decide)).trans ((g10 181 (by decide)).trans i9)) ?_
    rw [put_same]; show ν10 659 ^^^ ν10 705 = _
    rw [(g10 659 (by decide)).trans a9, r10, ← rep_add]; rfl
  · have hz : ν3 173 ||| (ν3 174 ||| ν3 175) = 0 := hz
    rw [b0, b1, b2, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff] at hz
    have z : ∀ x : F, rep x = 0 → x = zero := fun x h => rep_inj (h.trans rep_zero.symm)
    refine fin ν3 s3' ((k3 181 (by omega)).trans i) ?_
    rw [k3 659 (by omega), acc]
    show _ = rep (add (sumTo _ op) (opTerm γ γ2 B r ρ op))
    rw [opTerm, comb, z _ hz.1, z _ hz.2.1, z _ hz.2.2, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero, LawfulCommRing.add_zero, LawfulCommRing.zero_mul, LawfulCommRing.add_zero]

theorem fold_wp {bk rv k cv : Nat} {γ γ2 scale : F} {B r ρ rI ρW : Nat → F} {μ : Mem} (h1 : Γ 1 = some mulSpec) (h13 : Γ fnEqEval = some eqEvalSpec) (hs : Γ fnShiftBil = some shiftSpec)
    (h : (foldSpec bk rv k cv γ γ2 scale B r ρ rI ρW).pre μ) : foldAllS.wp data Γ rank ((foldSpec bk rv k cv γ γ2 scale B r ρ rI ρW).post μ) μ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have h : FoldArgs bk rv k cv γ γ2 scale B r ρ rI ρW μ := h
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.small
  have d : ∀ {i}, (149 ≤ i ∧ i ≤ 152) ∨ i = 181 ∨ i = 659 → foldD i := fun h => by simp only [foldD]; omega
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  refine wp_for 512 (fun op ν => op ≤ 512 ∧ ν 181 = op ∧ ν 659 = rep (sumTo (opTerm γ γ2 B r ρ) op) ∧ Same foldD μ ν) ?_ ?_ ?_ ?_
  · exact ⟨by decide, put_same _ _ _, (put_ne _ _ (by decide)).trans ((put_same _ _ _).trans rep_zero.symm), ((Same.refl _ _).put (d (by decide))).put (d (by decide))⟩
  · intro op ν ⟨a, b, _⟩
    exact ⟨a, ⟨o 181 (by decide), trivial⟩, by rw [lt_ev (show (X.r (R 53)).ev data ν = op from b) (show (X.k 512).ev data ν = 512 from rfl), ite01]⟩
  · intro op ν _ hop ⟨_, b, c, e⟩
    exact foldOp_wp h1 hs h hop e b c
  · intro ν ⟨_, _, acc, s⟩
    have hν := h.same s
    have v1 : (X.sub (.r 391) (.r (Fr 64))).ev data ν = rv - k := by show (2 ^ 256 + ν 391 - ν 720) % 2 ^ 256 = _; rw [hν.rows, hν.copies]; omega
    have ea : (X.adr (.k (mROut + 6 * 32)) (.sub (.r 391) (.r (Fr 64)))).ev data ν = 32 * (606 + (rv - k)) := adr_ev (p := 606) rfl v1 (by omega)
    refine ⟨by decide, ⟨trivial, ⟨o 391 (by decide), o 720 (by decide)⟩, trivial⟩, ?_⟩
    rw [ea]
    let ν1 := put ν 150 (32 * (606 + (rv - k)))
    have eb : (X.adr (.k (mRho + 6 * 32)) (.r (Fr 65))).ev data ν1 = 32 * (630 + cv) := adr_ev (p := 630) rfl ((put_ne _ _ (by decide)).trans hν.words) (by omega)
    refine ⟨by decide, ⟨trivial, o 721 (by decide), trivial⟩, ?_⟩
    rw [show put ν (R 22) (32 * (606 + (rv - k))) = ν1 from rfl, eb]
    let ν2 := put ν1 151 (32 * (630 + cv))
    refine ⟨by decide, o 720 (by decide), ?_⟩
    rw [show put ν1 (R 23) (32 * (630 + cv)) = ν2 from rfl, show (X.r (Fr 64)).ev data ν2 = k from (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans hν.copies)]
    let ν3 := put ν2 149 k
    have s3' : Same foldD μ ν3 := ((s.put (d (by decide))).put (d (by decide))).put (d (by decide))
    have h3 := h.same s3'
    have A1 : Arr ν3 (606 + (rv - k)) k (fun j => rI (rv - k + j)) := fun j hj => by rw [Nat.add_assoc]; exact h3.ptI _ (by omega)
    have A2 : Arr ν3 (630 + cv) k (fun j => ρW (cv + j)) := fun j hj => by rw [Nat.add_assoc]; exact h3.ptW _ (by omega)
    have g1 : ν3 149 = k := put_same _ _ _
    have g2 : ν3 150 = 32 * (606 + (rv - k)) := (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
    have g3 : ν3 151 = 32 * (630 + cv) := (put_ne _ _ (by decide)).trans (put_same _ _ _)
    refine ⟨eqEvalSpec, h13, ⟨k, _, _, _, _, g1, g2, g3, by omega, by omega, by omega, by omega, A1, A2⟩, fun ν4 _ hp => ?_⟩
    obtain ⟨r4, g4⟩ := hp k _ _ _ _ g1 g2 g3 A1 A2
    have s4' := s3'.step g4 (fun i hi => by simp only [foldD]; omega)
    have h4 := h.same s4'
    have a4 : ν4 659 = rep (sumTo (opTerm γ γ2 B r ρ) 512) := (g4 659 (by omega)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans acc)))
    refine wp_mul h1 (by decide) (o 176 (by decide)) h4.sc (fun v => ⟨o 152 (by decide), (put_ne _ _ (by decide)).trans r4⟩) fun ν5 g5 r5 => ?_
    have s5' := s4'.step g5 (fun i hi => by simp only [foldD, Fr] at *; omega)
    refine wp_mul h1 (by decide) (o 684 (by decide)) r5 (fun v => ⟨o 659 (by decide), (put_ne _ _ (by decide)).trans ((g5 659 (by decide)).trans a4)⟩) fun ν6 g6 r6 => ?_
    exact ⟨r6, s5'.step g6 (fun i hi => by simp only [foldD, Fr] at *; omega)⟩

/-! ## The constants -/

/-- The constant of side `σ` of row `i`. -/
def constAt (data : Bytes) (C i σ : Nat) : Nat := leVal (wordAt' data (C + (24 * i + 8 * σ))) 8

theorem leVal8_lt (w : Nat) : leVal w 8 < 2 ^ 64 := by
  have b : ∀ (k : Nat), k < 8 → (((w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256 < 2 ^ 64 := fun k hk => by
    have h : (w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff < 2 ^ 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show 8 * k < 2 ^ 256 by omega)]
    calc _ < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
      _ = 2 ^ (8 + 8 * k) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have key : ∀ (l : List Nat) (v : Nat), (∀ k ∈ l, k < 8) → v < 2 ^ 64 →
      l.foldl (fun acc k => acc ||| (((w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256) v < 2 ^ 64 := by
    intro l
    induction l with
    | nil => intro v _ h; exact h
    | cons k l ih => intro v h hv; exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) (Nat.or_lt_two_pow hv (b k (h k List.mem_cons_self)))
  exact key _ _ (fun k hk => List.mem_range.1 hk) (by decide)

/-- The `eq`-weighted sum of a side's constants over the rows. -/
def constSum (data : Bytes) (C : Nat) (eI r : Nat → F) (σ n : Nat) : F := sumTo (fun i => mul (eI i) (bitSum (eqN r 6) (constAt data C i σ) 64)) n

/-! ### A row of zeros -/

theorem takeD_split : ∀ (m n : Nat) (l : List UInt8), List.takeD (m + n) l 0 = List.takeD m l 0 ++ List.takeD n (l.drop m) 0
  | 0, n, l => by simp [List.takeD]
  | m + 1, n, l => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show l.headD 0 :: List.takeD (m + n) l.tail 0 = l.headD 0 :: (List.takeD m l.tail 0 ++ List.takeD n (l.drop (m + 1)) 0)
    rw [takeD_split m n l.tail]
    cases l <;> simp

theorem range_split (cd : Bytes) (o m n : Nat) : range cd o (m + n) = range cd o m ++ range cd (o + m) n := by
  show List.takeD (m + n) (cd.drop o) 0 = List.takeD m (cd.drop o) 0 ++ List.takeD n (cd.drop (o + m)) 0
  rw [takeD_split, List.drop_drop]

/-- When the first 24 bytes at `p` are zero, so are the first eight at `p + j`. -/
theorem word_zero {cd : Bytes} {p j : Nat} (h : wordAt' cd p >>> 64 = 0) (hj : j ≤ 16) : wordAt' cd (p + j) < 2 ^ 192 := by
  have e1 : range cd p 32 = range cd p j ++ (range cd (p + j) 8 ++ range cd (p + j + 8) (24 - j)) := by
    rw [← range_split, ← range_split]; congr 1; omega
  have e2 : range cd (p + j) 32 = range cd (p + j) 8 ++ range cd (p + j + 8) 24 := by rw [← range_split]
  have lt := Bytes.toNat_lt (range cd (p + j + 8) 24)
  rw [range_length] at lt
  unfold wordAt' at *
  rw [e1, toNat_append, toNat_append, range_length, Nat.shiftRight_eq_div_pow] at h
  rw [e2, toNat_append, range_length]
  generalize Bytes.toNat (range cd (p + j) 8) = a at *
  have big : (2 : Nat) ^ 64 ≤ 256 ^ (24 - j) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (show 0 < 256 by decide) (show 8 ≤ 24 - j by omega))
  have lt64 := (Nat.div_eq_zero_iff.1 h).resolve_left (by decide)
  have a0 : a = 0 := by
    by_cases q : a = 0
    · exact q
    · have := Nat.mul_le_mul_right (256 ^ (24 - j)) (show 1 ≤ a by omega)
      omega
  rw [a0, Nat.zero_mul, Nat.zero_add]
  exact Nat.lt_of_lt_of_le lt (by decide)

theorem leVal8_zero {w : Nat} (h : w < 2 ^ 192) : leVal w 8 = 0 := by
  have z : ∀ k, k < 8 → (((w >>> ((248 - 8 * k) % 2 ^ 256)) &&& 0xff) <<< ((8 * k) % 2 ^ 256)) % 2 ^ 256 = 0 := fun k hk => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_and, Nat.zero_shiftLeft, Nat.zero_mod]
  simp only [leVal, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl_cons, List.foldl_nil, z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide),
    z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide), Nat.or_self]

/-- **A row whose 24 bytes are zero has three zero constants.** -/
theorem constAt_zero {data : Bytes} {C i σ : Nat} (h : wordAt' data (C + 24 * i) >>> 64 = 0) (hσ : σ < 3) : constAt data C i σ = 0 := by
  unfold constAt
  rw [← Nat.add_assoc]; exact leVal8_zero (word_zero h (by omega))

theorem bitSum_zero (t : Nat → F) : ∀ n, bitSum t 0 n = zero
  | 0 => rfl
  | n + 1 => by simp only [bitSum, bitSum_zero t n, Nat.zero_testBit, Bool.false_eq_true, ite_false, LawfulCommRing.add_zero]

/-! ### The two tables -/

/-- The words that filling a table of `m` variables at word `d` changes. -/
def tableD (d m i : Nat) : Prop := (147 ≤ i ∧ i ≤ 149) ∨ i = 152 ∨ fillD d m i

/-- The table `eq(z, ·)` at word `d`, of the `m` coordinates at word `s`. -/
theorem eqFill_call {dst x n : X} {Q : Mem → Prop} {μ : Mem} {d s m : Nat} {z : Nat → F} (hf : Γ fnEqFill = some eqFillSpec)
    (hd : ∀ v, dst.ok data (put μ (R 24) v) ∧ dst.ev data (put μ (R 24) v) = 32 * d)
    (hx : ∀ v u, x.ok data (put (put μ (R 24) v) (R 19) u) ∧ x.ev data (put (put μ (R 24) v) (R 19) u) = 32 * s)
    (hn : ∀ v u t, n.ok data (put (put (put μ (R 24) v) (R 19) u) (R 20) t) ∧ n.ev data (put (put (put μ (R 24) v) (R 19) u) (R 20) t) = m)
    (arr : Arr μ s m z) (big : 192 ≤ d ∧ 192 ≤ s ∧ s + m < 2 ^ 58 ∧ d + 2 ^ m < 2 ^ 58) (apart : s + m ≤ d ∨ d + 2 ^ m ≤ s)
    (h : ∀ ν, (∀ i, i < 2 ^ m → ν (d + i) = rep (eqN z m i)) → Same (tableD d m) μ ν → Q ν) : (S.eqFillTo dst x n).wp data Γ rank Q μ := by
  refine ⟨by decide, trivial, by decide, (hd _).1, ?_⟩
  rw [(hd _).2]
  refine ⟨by decide, (hx _ _).1, ?_⟩
  rw [(hx _ _).2]
  refine ⟨by decide, (hn _ _ _).1, ?_⟩
  rw [(hn _ _ _).2]
  let ξ := put (put (put (put μ 152 (1 % 2 ^ 256)) 147 (32 * d)) 148 (32 * s)) 149 m
  have k : ∀ j, ¬ (147 ≤ j ∧ j ≤ 149) → j ≠ 152 → ξ j = μ j := fun j a b => (put_ne _ _ (by omega)).trans ((put_ne _ _ (by omega)).trans ((put_ne _ _ (by omega)).trans (put_ne _ _ b)))
  have args : FillArgs ξ m s d z one := by
    refine ⟨put_same _ _ _, ?_, ?_, ?_, fun i hi => (k _ (by omega) (by omega)).trans (arr i hi), big, apart⟩
    · exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
    · exact (put_ne _ _ (by decide)).trans (put_same _ _ _)
    · exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_same _ _ _).trans rep_one.symm)))
  refine ⟨eqFillSpec, hf, ⟨_, _, _, _, _, args⟩, fun ν _ hν => ?_⟩
  obtain ⟨tab, g⟩ := hν _ _ _ _ _ args
  refine h ν (fun i hi => (tab i hi).trans (by rw [LawfulCommRing.one_mul])) fun j hj => ?_
  have hj' : ¬ ((147 ≤ j ∧ j ≤ 149) ∨ j = 152 ∨ fillD d m j) := hj
  exact (g j fun e => hj' (.inr (.inr e))).trans (k j (fun e => hj' (.inl e)) fun e => hj' (.inr (.inl e)))

/-- What `fConst` finds: one copy has `N` rows in `n` variables, the low `a` of them for the table at word `lB` and the others for
the one at word `eB`. -/
structure ConstArgs (eB lB n a k N C : Nat) (γ γ2 scale t0 : F) (r rI : Nat → F) (μ : Mem) : Prop where
  gamma : μ 389 = rep γ
  gamma2 : μ 657 = rep γ2
  sc : μ 176 = rep scale
  target : μ 177 = rep t0
  rows : μ 184 = N
  consts : μ 186 = C
  high : μ 189 = 32 * eB
  low : μ 727 = 32 * lB
  lowVars : μ 725 = a
  vars : μ 391 = n + k
  copies : μ 720 = k
  tr : Arr μ 512 64 (eqN r 6)
  ptI : Arr μ 606 (n + k) rI
  small : n + k ≤ 14 ∧ a ≤ n ∧ N ≤ 2 ^ n ∧ 4096 ≤ eB ∧ eB + 2 ^ (n - a) ≤ lB ∧ lB < 2 ^ 40 ∧ C < 2 ^ 63

/-- The words that `fConst` changes: its registers, the nibble tables, and the tables of `b` and of `a` variables. -/
def constD (eB lB b a : Nat) (i : Nat) : Prop := (128 ≤ i ∧ i ≤ 137) ∨ (147 ≤ i ∧ i ≤ 159) ∨ i = 177 ∨ i = 181 ∨ i = 658 ∨ (660 ≤ i ∧ i ≤ 662) ∨ i = 668 ∨ (705 ≤ i ∧ i ≤ 706) ∨
  (768 ≤ i ∧ i < 1024) ∨ (eB ≤ i ∧ i < eB + 2 ^ b) ∨ (lB ≤ i ∧ i < lB + 2 ^ a)

def constSpec (data : Bytes) (eB lB n a k N C : Nat) (γ γ2 scale t0 : F) (r rI : Nat → F) : Spec where
  pre μ := ConstArgs eB lB n a k N C γ γ2 scale t0 r rI μ
  post μ ν := (∀ x, x < 2 ^ (n - a) → ν (eB + x) = rep (eqN (fun j => rI (a + j)) (n - a) x)) ∧ (∀ x, x < 2 ^ a → ν (lB + x) = rep (eqN rI a x)) ∧
    ν 177 = rep (add t0 (mul scale (add (constSum data C (eqN rI n) r 0 N) (add (mul γ (constSum data C (eqN rI n) r 1 N)) (mul γ2 (constSum data C (eqN rI n) r 2 N)))))) ∧
    Same (constD eB lB (n - a) a) μ ν

/-- Read the actual postcondition of the nibble call at `fConst`'s source
table. Between that call and a constant-side read, only the 256 table
cells must stay fixed. -/
theorem const_nibbles {before after now : Mem} {t : Nat → F}
    (ptr : before 154 = 32 * 512) (src : Arr before 512 64 t)
    (made : nibblesSpec.post before after)
    (kept : ∀ j, 768 ≤ j → j < 1024 → now j = after j) : Nibbles now t := by
  intro n hn e he
  rw [kept _ (by omega) (by omega)]
  exact (made 512 t ptr src).1 n hn e he

/-- A memory image with the specified table exists for every source, including
the six-variable equality table. Changing the empty subset's sum invalidates it. -/
theorem nibble_table_witness (t : Nat → F) :
    ∃ μ : Mem, Nibbles μ t ∧ ¬ Nibbles (put μ 768 1) t := by
  refine ⟨fun i => rep (bitSum (fun k => t (4 * ((i - 768) / 16) + k)) ((i - 768) % 16) 4), ?_, ?_⟩
  · intro n hn e he
    dsimp only
    rw [show (768 + 16 * n + e - 768) / 16 = n by omega,
        show (768 + 16 * n + e - 768) % 16 = e by omega]
  · intro bad
    have cell := bad 0 (by decide) 0 (by decide)
    rw [bitSum_zero, rep_zero] at cell
    exact (by decide : (1 : Nat) ≠ 0) cell

/-- One side's constant, added to its sum. -/
theorem constSide_wp {ν : Mem} {Q : Mem → Prop} {C i σ : Nat} {e a : F} {t : Nat → F} (h1 : Γ 1 = some mulSpec) (hm : Γ fnMleU64 = some mleSpec) (hσ : σ < 3) (hi : i < 2 ^ 14) (hC : C < 2 ^ 63) (c58 : ν 186 = C)
    (i53 : ν 181 = i) (e2 : ν 658 = rep e) (acc : ν (660 + σ) = rep a) (nb : Nibbles ν t)
    (h : ∀ ξ, ξ (660 + σ) = rep (add a (mul e (bitSum t (constAt data C i σ) 64))) → Same (fun j => (128 ≤ j ∧ j ≤ 137) ∨ (153 ≤ j ∧ j ≤ 155) ∨ j = 660 + σ ∨ j = 668 ∨ j = 705) ν ξ → Q ξ) :
    (constSideS σ).wp data Γ rank Q ν := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  let c := constAt data C i σ
  have hc : c < 2 ^ 64 := leVal8_lt _
  refine ⟨by decide, leX_ok (w := .cd (.add (.r (R 58)) (.add (.mul (.r (R 53)) (.k 24)) (.k (8 * σ))))) ⟨o 186 (by decide), ⟨o 181 (by decide), trivial⟩, trivial⟩ 8, ?_⟩
  have v : (leX 8 (.cd (.add (.r (R 58)) (.add (.mul (.r (R 53)) (.k 24)) (.k (8 * σ)))))).ev data ν = c := by
    rw [leX_ev]
    show leVal (wordAt' data ((ν 186 + ((ν 181 * (24 % 2 ^ 256)) % 2 ^ 256 + (8 * σ) % 2 ^ 256) % 2 ^ 256) % 2 ^ 256)) 8 = _
    rw [c58, i53, show (C + ((i * (24 % 2 ^ 256)) % 2 ^ 256 + (8 * σ) % 2 ^ 256) % 2 ^ 256) % 2 ^ 256 = C + (24 * i + 8 * σ) by omega]; rfl
  rw [v]
  let ν1 := put ν 668 c
  have g12 : ν1 668 = c := put_same _ _ _
  refine ⟨o 668 (by decide), fun _ => ?_, fun hz => ?_⟩
  · refine ⟨by decide, o 668 (by decide), ?_⟩
    rw [show put ν (Fr 12) c = ν1 from rfl, show (X.r (Fr 12)).ev data ν1 = c from g12]
    let ν2 := put ν1 153 c
    have k2 : ∀ j, j ≠ 668 → j ≠ 153 → ν2 j = ν j := fun j a b => (put_ne _ _ b).trans (put_ne _ _ a)
    have g25 : ν2 153 = c := put_same _ _ _
    refine ⟨mleSpec, hm, by show ν2 153 < _; rw [g25]; exact hc, fun ν3 _ h3 => ?_⟩
    obtain ⟨r3, g3⟩ := h3 t fun n hn e he => (k2 _ (by omega) (by omega)).trans (nb n hn e he)
    rw [show put ν1 (R 25) c 153 = c from g25] at r3
    have k3 : ∀ j, j ≠ 668 → j ≠ 153 → j ≠ 155 → ν3 j = ν j := fun j a b d => (g3 j d).trans (k2 j a b)
    refine wp_mul h1 (by decide) (o 658 (by decide)) ((k3 658 (by decide) (by decide) (by decide)).trans e2) (fun v => ⟨o 155 (by decide), (put_ne _ _ (by decide)).trans r3⟩) fun ν4 g4 r4 => ?_
    refine ⟨by omega, ⟨by show 660 + σ < _; omega, o 705 (by decide)⟩, h _ ?_ fun j hj => ?_⟩
    · rw [put_same]; show ν4 (660 + σ) ^^^ ν4 705 = _
      rw [g4 _ (by simp only [Fr]; omega), k3 _ (by omega) (by omega) (by omega), acc, r4, ← rep_add]
    · have hj' : ¬ ((128 ≤ j ∧ j ≤ 137) ∨ (153 ≤ j ∧ j ≤ 155) ∨ j = 660 + σ ∨ j = 668 ∨ j = 705) := hj
      rw [put_ne _ _ (by omega), g4 j (by simp only [Fr]; omega)]; exact k3 j (by omega) (by omega) (by omega)
  · have c0 : c = 0 := g12.symm.trans hz
    refine h ν1 ?_ fun j hj => put_ne _ _ fun e => hj (.inr (.inr (.inr (.inl e))))
    rw [show ν1 (660 + σ) = ν (660 + σ) from put_ne _ _ (by omega), acc, show constAt data C i σ = 0 from c0, bitSum_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem const_wp {eB lB n a k N C : Nat} {γ γ2 scale t0 : F} {r rI : Nat → F} {μ : Mem} (h1 : Γ 1 = some mulSpec) (hf : Γ fnEqFill = some eqFillSpec) (hn : Γ fnNibbles = some nibblesSpec)
    (hm : Γ fnMleU64 = some mleSpec) (h : (constSpec data eB lB n a k N C γ γ2 scale t0 r rI).pre μ) : constS.wp data Γ rank ((constSpec data eB lB n a k N C γ γ2 scale t0 r rI).post μ) μ := by
  have o : ∀ i, i < 1000 → i < 2 ^ 64 := fun i h => Nat.lt_trans h (by decide)
  have h : ConstArgs eB lB n a k N C γ γ2 scale t0 r rI μ := h
  obtain ⟨s2, sa, s3, s4, se, s5, s6⟩ := h.small
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
  have eb : a + b - a = b := by omega
  show S.wp data Γ rank constS (fun ν => (∀ x, x < 2 ^ (a + b - a) → ν (eB + x) = rep (eqN (fun j => rI (a + j)) (a + b - a) x)) ∧ (∀ x, x < 2 ^ a → ν (lB + x) = rep (eqN rI a x)) ∧
    ν 177 = rep (add t0 (mul scale (add (constSum data C (eqN rI (a + b)) r 0 N) (add (mul γ (constSum data C (eqN rI (a + b)) r 1 N)) (mul γ2 (constSum data C (eqN rI (a + b)) r 2 N)))))) ∧
    Same (constD eB lB (a + b - a) a) μ ν) μ
  rw [eb] at se ⊢
  have pa : 2 ^ a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have pb : 2 ^ b ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have pn : 2 ^ (a + b) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have sl : 4096 ≤ lB := by have := Nat.two_pow_pos b; omega
  let D : Nat → Prop := fun j => constD eB lB b a j ∧ j ≠ 177
  -- the table over the high variables, then the one over the low
  show S.wp data Γ rank (S.eqFillTo _ _ _) (S.wp data Γ rank _ _) μ
  refine eqFill_call (d := eB) (s := 606 + a) (m := b) (z := fun j => rI (a + j)) hf (fun v => ⟨o 189 (by decide), (put_ne _ _ (by decide)).trans h.high⟩)
    (fun v u => ⟨⟨trivial, o 725 (by decide), trivial⟩, adr_ev (p := 606) (k := a) rfl ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans h.lowVars)) (by omega)⟩)
    (fun v u t => ⟨⟨⟨o 391 (by decide), o 720 (by decide)⟩, o 725 (by decide)⟩, ?_⟩) (fun i hi => by rw [Nat.add_assoc]; exact h.ptI _ (by omega)) ⟨by omega, by omega, by omega, by omega⟩ (.inl (by omega)) fun ν0 tH g0 => ?_
  · have q : ∀ j, j ≠ 148 → j ≠ 147 → j ≠ 152 → put (put (put μ (R 24) v) (R 19) u) (R 20) t j = μ j := fun j a b c => (put_ne _ _ a).trans ((put_ne _ _ b).trans (put_ne _ _ c))
    show (2 ^ 256 + (2 ^ 256 + put (put (put μ (R 24) v) (R 19) u) (R 20) t 391 - put (put (put μ (R 24) v) (R 19) u) (R 20) t 720) % 2 ^ 256 - put (put (put μ (R 24) v) (R 19) u) (R 20) t 725) % 2 ^ 256 = _
    rw [q 391 (by decide) (by decide) (by decide), q 720 (by decide) (by decide) (by decide), q 725 (by decide) (by decide) (by decide), h.vars, h.copies, h.lowVars]; omega
  have k0 : ∀ j, j < 4096 → ¬ ((128 ≤ j ∧ j ≤ 137) ∨ (147 ≤ j ∧ j ≤ 149) ∨ j = 152 ∨ (156 ≤ j ∧ j ≤ 158)) → ν0 j = μ j := fun j a b => g0 j (by simp only [tableD, fillD]; omega)
  show S.wp data Γ rank (S.eqFillTo _ _ _) (S.wp data Γ rank _ _) ν0
  refine eqFill_call (d := lB) (s := 606) (m := a) (z := rI) hf (fun v => ⟨o 727 (by decide), (put_ne _ _ (by decide)).trans ((k0 727 (by decide) (by decide)).trans h.low)⟩)
    (fun v u => ⟨trivial, rfl⟩) (fun v u t => ⟨o 725 (by decide), (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((k0 725 (by decide) (by decide)).trans h.lowVars)))⟩)
    (fun i hi => (k0 _ (by omega) (by omega)).trans (h.ptI i (by omega))) ⟨by omega, by decide, by omega, by omega⟩ (.inl (by omega)) fun ν1 tL g1 => ?_
  have k1 : ∀ j, ¬ D j → ν1 j = μ j := fun j hj => by
    have hj' := hj; simp only [D, constD] at hj'
    exact (g1 j (by simp only [tableD, fillD]; omega)).trans (g0 j (by simp only [tableD, fillD]; omega))
  have tH1 : ∀ x, x < 2 ^ b → ν1 (eB + x) = rep (eqN (fun j => rI (a + j)) b x) := fun x hx => (g1 _ (by simp only [tableD, fillD]; omega)).trans (tH x hx)
  -- the nibble tables
  let ν2 := put ν1 154 (32 * 512)
  have a26 : ν2 154 = 32 * 512 := put_same _ _ _
  have tr2 : Arr ν2 512 64 (eqN r 6) := fun i hi => (put_ne _ _ (by omega)).trans ((k1 _ (by simp only [D, constD]; omega)).trans (h.tr i hi))
  refine ⟨by decide, trivial, nibblesSpec, hn, ⟨512, eqN r 6, a26, by decide, by decide, tr2⟩, fun ν3 _ h3 => ?_⟩
  have g3 := (h3 512 (eqN r 6) a26 tr2).2
  let ν4 := put (put (put (put ν3 660 0) 661 0) 662 0) 181 0
  have k4 : ∀ j, ¬ (660 ≤ j ∧ j ≤ 662) → j ≠ 181 → ν4 j = ν3 j := fun j a b => (put_ne _ _ b).trans ((put_ne _ _ (by omega)).trans ((put_ne _ _ (by omega)).trans (put_ne _ _ (by omega))))
  have k3 : ∀ j, ¬ D j → ν4 j = μ j := fun j hj => by
    have hj' := hj; simp only [D, constD] at hj'
    rw [k4 j (by omega) (by omega)]
    exact (g3 j (by omega)).trans ((put_ne _ _ (by simp only [R]; omega)).trans (k1 j hj))
  have up4 : ∀ j, 4096 ≤ j → ν4 j = ν1 j := fun j hj => (k4 _ (by omega) (by omega)).trans ((g3 _ (by omega)).trans (put_ne _ _ (by simp only [R]; omega)))
  refine ⟨by decide, trivial, by decide, trivial, by decide, trivial, by decide, trivial, ?_⟩
  show S.wp data Γ rank _ _ ν4
  let eI := eqN rI (a + b)
  let E : Nat → Prop := fun j => (128 ≤ j ∧ j ≤ 137) ∨ (153 ≤ j ∧ j ≤ 155) ∨ j = 181 ∨ j = 658 ∨ (660 ≤ j ∧ j ≤ 662) ∨ j = 668 ∨ j = 705
  refine wp_for N (fun i ν => i ≤ N ∧ ν 181 = i ∧ (∀ σ, σ < 3 → ν (660 + σ) = rep (constSum data C eI r σ i)) ∧ Same E ν4 ν) ?_ ?_ ?_ ?_
  · refine ⟨Nat.zero_le _, put_same _ _ _, fun σ hσ => ?_, Same.refl _ _⟩
    have z : ∀ σ : Fin 3, ν4 (660 + σ.val) = 0 := by
      intro ⟨σ, hσ⟩
      rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with rfl | rfl | rfl
      · show ν4 660 = 0; exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _)))
      · show ν4 661 = 0; exact (put_ne _ _ (by decide)).trans ((put_ne _ _ (by decide)).trans (put_same _ _ _))
      · show ν4 662 = 0; exact (put_ne _ _ (by decide)).trans (put_same _ _ _)
    exact (z ⟨σ, hσ⟩).trans rep_zero.symm
  · intro i ν ⟨a, b, _, e⟩
    refine ⟨a, ⟨o 181 (by decide), o 184 (by decide)⟩, ?_⟩
    rw [lt_ev (show (X.r (R 53)).ev data ν = i from b) (show (X.r (R 56)).ev data ν = N from (e 184 (by simp only [E]; omega)).trans ((k3 184 (by simp only [D, constD]; omega)).trans h.rows)), ite01]
  · intro i ν _ hi ⟨_, i53, acc, e⟩
    have hi2 : i < 2 ^ (a + b) := Nat.lt_of_lt_of_le hi s3
    have f : ∀ j, j = 184 ∨ j = 186 ∨ j = 189 ∨ j = 725 ∨ j = 727 → ν j = μ j := fun j hj => (e j (by simp only [E]; omega)).trans (k3 j (by simp only [D, constD]; omega))
    have fin : ∀ ξ, Same E ν4 ξ → ξ 181 = i → (∀ σ, σ < 3 → ξ (660 + σ) = rep (constSum data C eI r σ (i + 1))) →
        (S.up (R 53)).wp data Γ rank (fun ν => i + 1 ≤ N ∧ ν 181 = i + 1 ∧ (∀ σ, σ < 3 → ν (660 + σ) = rep (constSum data C eI r σ (i + 1))) ∧ Same E ν4 ν) ξ := fun ξ s q c =>
      ⟨by decide, ⟨o 181 (by decide), trivial⟩, hi, by rw [put_same]; show (ξ 181 + 1 % 2 ^ 256) % 2 ^ 256 = _; rw [q]; omega,
        fun σ hσ => (put_ne _ _ (by simp only [R]; omega)).trans (c σ hσ), s.put (.inr (.inr (.inl rfl)) : E 181)⟩
    refine ⟨⟨⟨o 186 (by decide), o 181 (by decide), trivial⟩, trivial⟩, fun _ => ?_, fun hz => ?_⟩
    rotate_left
    · -- a row without constants
      have hz : wordAt' data ((ν 186 + (ν 181 * (24 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256) >>> (64 % 2 ^ 256) = 0 := hz
      rw [f 186 (by simp), h.consts, i53, show (C + (i * (24 % 2 ^ 256)) % 2 ^ 256) % 2 ^ 256 = C + 24 * i by omega] at hz
      refine fin ν e i53 fun σ hσ => (acc σ hσ).trans ?_
      show _ = rep (add (constSum data C eI r σ i) (mul (eI i) (bitSum (eqN r 6) (constAt data C i σ) 64)))
      rw [constAt_zero hz hσ, bitSum_zero, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    -- the row's weight
    have il : i % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
    have ih : i / 2 ^ a < 2 ^ b := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hi2)
    have la : ν 725 = a := (f 725 (by simp)).trans h.lowVars
    have bH : ν 189 = 32 * eB := (f 189 (by simp)).trans h.high
    have bL : ν 727 = 32 * lB := (f 727 (by simp)).trans h.low
    have vH : (X.shr (.r (R 53)) (.r (Fr 69))).ev data ν = i / 2 ^ a := by show ν 181 >>> ν 725 = _; rw [i53, la, Nat.shiftRight_eq_div_pow]
    have vL : ∀ v, (X.and (.r (R 53)) (.sub (.shl (.k 1) (.r (Fr 69))) (.k 1))).ev data (put ν 128 v) = i % 2 ^ a := fun v => by
      show put ν 128 v 181 &&& ((2 ^ 256 + ((1 % 2 ^ 256) <<< put ν 128 v 725) % 2 ^ 256 - 1 % 2 ^ 256) % 2 ^ 256) = _
      rw [put_ne _ _ (by decide), put_ne _ _ (by decide), i53, la, show (2 ^ 256 + ((1 % 2 ^ 256) <<< a) % 2 ^ 256 - 1 % 2 ^ 256) % 2 ^ 256 = 2 ^ a - 1 by
        rw [Nat.shiftLeft_eq]; omega, Nat.and_two_pow_sub_one_eq_mod]
    show S.wp data Γ rank (S.mulTo (Fr 2) _ _) (S.wp data Γ rank _ _) ν
    refine wp_mul (x := eqN (fun j => rI (a + j)) b (i / 2 ^ a)) (y := eqN rI a (i % 2 ^ a)) h1 (by decide)
      (idx_ok (p := eB) (k := i / 2 ^ a) (o 189 (by decide)) ⟨o 181 (by decide), o 725 (by decide)⟩ bH vH (by omega))
      ((idx_ev (data := data) (μ := ν) (b := .r (R 61)) (i := .shr (.r (R 53)) (.r (Fr 69))) (p := eB) (k := i / 2 ^ a) bH vH (by omega)).trans ((e _ (by simp only [E]; omega)).trans ((up4 _ (by omega)).trans (tH1 _ ih))))
      (fun v => ⟨idx_ok (p := lB) (k := i % 2 ^ a) (o 727 (by decide)) ⟨o 181 (by decide), ⟨trivial, o 725 (by decide)⟩, trivial⟩ ((put_ne _ _ (by decide)).trans bL) (vL v) (by omega),
        (idx_ev (data := data) (μ := put ν 128 v) (b := .r (Fr 71)) (i := .and (.r (R 53)) (.sub (.shl (.k 1) (.r (Fr 69))) (.k 1))) (p := lB) (k := i % 2 ^ a) ((put_ne _ _ (by decide)).trans bL) (vL v) (by omega)).trans
          ((put_ne _ _ (by omega)).trans ((e _ (by simp only [E]; omega)).trans ((up4 _ (by omega)).trans (tL _ il))))⟩) fun ξ0 g0 r0 => ?_
    have wt : ξ0 658 = rep (eI i) := r0.trans (by
      have sp := eqN_split rI a il (i / 2 ^ a) b
      rw [Nat.div_add_mod] at sp
      show _ = rep (eqN rI (a + b) i)
      rw [sp, LawfulCommRing.mul_comm])
    have e0 : Same E ν4 ξ0 := e.step g0 fun j hj => by simp only [E, Fr] at *; omega
    have nb' : ∀ ξ, Same E ν4 ξ → Nibbles ξ (eqN r 6) := fun ξ s =>
      const_nibbles a26 tr2 h3 fun j lo hi =>
        (s j (by simp only [E]; omega)).trans (k4 j (by omega) (by omega))
    have c' : ∀ ξ, Same E ν4 ξ → ξ 186 = C := fun ξ s => (s 186 (by simp only [E]; omega)).trans ((k3 186 (by simp only [D, constD]; omega)).trans h.consts)
    have sub : ∀ {σ : Nat} {j : Nat}, σ < 3 → (128 ≤ j ∧ j ≤ 137) ∨ (153 ≤ j ∧ j ≤ 155) ∨ j = 660 + σ ∨ j = 668 ∨ j = 705 → E j := fun hσ h => by simp only [E]; omega
    have hi14 : i < 2 ^ 14 := by omega
    have q0 : ∀ j, j = 181 ∨ (660 ≤ j ∧ j ≤ 662) → ξ0 j = ν j := fun j hj => g0 j (by simp only [Fr]; omega)
    show S.wp data Γ rank (constSideS 0) (S.wp data Γ rank _ _) ξ0
    refine constSide_wp (σ := 0) (e := eI i) h1 hm (by decide) hi14 s6 (c' ξ0 e0) ((q0 181 (by omega)).trans i53) wt ((q0 660 (by omega)).trans (acc 0 (by decide))) (nb' ξ0 e0) fun ξ1 r1 g1 => ?_
    have e1 := e0.step g1 fun j => sub (by decide)
    have q1 : ∀ j, j = 181 ∨ j = 658 ∨ j = 661 ∨ j = 662 → ξ1 j = ξ0 j := fun j hj => g1 j (by omega)
    show S.wp data Γ rank (constSideS 1) (S.wp data Γ rank _ _) ξ1
    refine constSide_wp (σ := 1) (e := eI i) h1 hm (by decide) hi14 s6 (c' ξ1 e1) ((q1 181 (by omega)).trans ((q0 181 (by omega)).trans i53)) ((q1 658 (by omega)).trans wt)
      ((q1 661 (by omega)).trans ((q0 661 (by omega)).trans (acc 1 (by decide)))) (nb' ξ1 e1) fun ξ2 r2 g2 => ?_
    have e2 := e1.step g2 fun j => sub (by decide)
    have q2 : ∀ j, j = 181 ∨ j = 658 ∨ j = 660 ∨ j = 662 → ξ2 j = ξ1 j := fun j hj => g2 j (by omega)
    show S.wp data Γ rank (constSideS 2) (S.wp data Γ rank _ _) ξ2
    refine constSide_wp (σ := 2) (e := eI i) h1 hm (by decide) hi14 s6 (c' ξ2 e2) ((q2 181 (by omega)).trans ((q1 181 (by omega)).trans ((q0 181 (by omega)).trans i53)))
      ((q2 658 (by omega)).trans ((q1 658 (by omega)).trans wt)) ((q2 662 (by omega)).trans ((q1 662 (by omega)).trans ((q0 662 (by omega)).trans (acc 2 (by decide))))) (nb' ξ2 e2) fun ξ3 r3 g3' => ?_
    have q3 : ∀ j, j = 181 ∨ j = 660 ∨ j = 661 → ξ3 j = ξ2 j := fun j hj => g3' j (by omega)
    refine fin ξ3 (e2.step g3' fun j => sub (by decide)) ((q3 181 (by omega)).trans ((q2 181 (by omega)).trans ((q1 181 (by omega)).trans ((q0 181 (by omega)).trans i53)))) fun σ hσ => ?_
    rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with rfl | rfl | rfl
    · exact (q3 660 (by omega)).trans ((q2 660 (by omega)).trans r1)
    · exact (q3 661 (by omega)).trans r2
    · exact r3
  · intro ν ⟨_, _, acc, e⟩
    have kν : ∀ j, ¬ D j → ν j = μ j := fun j hj => by
      have hj' := hj; simp only [D, constD] at hj'
      rw [e j (by simp only [E]; omega)]; exact k3 j hj
    have upν : ∀ j, 4096 ≤ j → ν j = ν1 j := fun j hj => (e _ (by simp only [E]; omega)).trans (up4 j hj)
    refine wp_mul h1 (by decide) (o 389 (by decide)) ((kν 389 (by simp only [D, constD]; omega)).trans h.gamma) (fun v => ⟨o 661 (by decide), (put_ne _ _ (by decide)).trans (acc 1 (by decide))⟩) fun ν5 g5 r5 => ?_
    refine wp_mul h1 (by decide) (o 657 (by decide)) ((g5 657 (by decide)).trans ((kν 657 (by simp only [D, constD]; omega)).trans h.gamma2))
      (fun v => ⟨o 662 (by decide), (put_ne _ _ (by decide)).trans ((g5 662 (by decide)).trans (acc 2 (by decide)))⟩) fun ν6 g6 r6 => ?_
    have q : ∀ v, (X.xors [.r (Fr 4), .r (Fr 49), .r (Fr 50)]).ok data (put ν6 128 v) ∧ (X.xors [.r (Fr 4), .r (Fr 49), .r (Fr 50)]).ev data (put ν6 128 v) =
        rep (add (constSum data C eI r 0 N) (add (mul γ (constSum data C eI r 1 N)) (mul γ2 (constSum data C eI r 2 N)))) := fun v => by
      refine ⟨⟨o 660 (by decide), o 705 (by decide), o 706 (by decide)⟩, ?_⟩
      show put ν6 128 v 660 ^^^ (put ν6 128 v 705 ^^^ put ν6 128 v 706) = _
      rw [put_ne _ _ (by decide), put_ne _ _ (by decide), put_ne _ _ (by decide), g6 660 (by decide), g5 660 (by decide), acc 0 (by decide), g6 705 (by decide), r5, r6, ← rep_add, ← rep_add]
    refine wp_mul h1 (by decide) (o 176 (by decide)) ((g6 176 (by decide)).trans ((g5 176 (by decide)).trans ((kν 176 (by simp only [D, constD]; omega)).trans h.sc))) q fun ν7 g7 r7 => ?_
    have t7 : ν7 177 = rep t0 := (g7 177 (by decide)).trans ((g6 177 (by decide)).trans ((g5 177 (by decide)).trans ((kν 177 (by simp only [D, constD]; omega)).trans h.target)))
    have up7 : ∀ j v, 4096 ≤ j → put ν7 (R 49) v j = ν1 j := fun j v hj => by
      rw [put_ne _ _ (by simp only [R]; omega), g7 _ (by simp only [Fr]; omega), g6 _ (by simp only [Fr]; omega), g5 _ (by simp only [Fr]; omega)]; exact upν j hj
    refine ⟨by decide, ⟨o 177 (by decide), o 705 (by decide)⟩, fun x hx => (up7 _ _ (by omega)).trans (tH1 x hx), fun x hx => (up7 _ _ (by omega)).trans (tL x hx), ?_, fun j hj => ?_⟩
    · rw [put_same]; show ν7 177 ^^^ ν7 705 = _
      rw [t7, r7, ← rep_add]
    · have hj' := hj; simp only [constD] at hj'
      rw [put_ne _ _ (by simp only [R]; omega), g7 _ (by simp only [Fr]; omega), g6 _ (by simp only [Fr]; omega), g5 _ (by simp only [Fr]; omega)]; exact kν j fun h => hj h.1
end

#assert_std_axioms fold_wp constAt_zero eqFill_call const_nibbles nibble_table_witness const_wp

end Dreggference.Evm.KeccakSlab.Run
