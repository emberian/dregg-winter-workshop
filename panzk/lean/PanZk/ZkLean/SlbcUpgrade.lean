-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SkewRatchetBounty
import PanZk.ZkLean.WordRatchet
import PanZk.ZkLean.SlbcUpgradeFloor

/-!
# What a certificate of `SlbcAdmits` says of a circuit

`SlbcAdmits` (`PanZk.ZkLean.SlbcUpgradeFloor`) is about a list of gates over numbers. `circuit` writes the list as rows of an `SLBC` circuit, the format that the prover loads, and a receiver takes a
circuit only if it is the one that `circuit` writes, with every place below its count of words and as many public words as the one in force: a relation reads a word that is not there as zero. Then of that circuit, over words of 64 bits:

* `keeps`: the public words of every accepted statement are within the floor;
* `serves`: for every request, `compute` gives a witness. It runs the gates in their order on the given words and needs nothing else, so whoever makes the request has it;
* `one_way`: and there is no other: two accepted statements with the same given words are one;
* `cheaper`: it has fewer rows than the budget.

`Line` is an account through any number of replacements. `floor_forever`, `served_forever` and `at_most_rows` say what stays and how often it can happen.
-/

namespace PanZk.ZkLean.SlbcUpgrade

set_option autoImplicit false

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open PanZk.ZkLean.VaultFloor (num add_eq mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Le Lt le_iff lt_iff)
open PanZk.ZkLean.WordRatchetFloor (modulus cons isIn allIn)
open PanZk.ZkLean.WordRatchet (modulus_eq isIn_cons)
open SlbcUpgradeFloor

/-! ## The rows of the gates -/

abbrev W64 := Nat → BitVec 64

/-- The number of its bits (`VaultFloor.num`), for whoever computes it. -/
def value : VaultFloor.Bits → Nat
  | .nil => 0
  | .b0 b => 2 * value b
  | .b1 b => 2 * value b + 1

theorem value_eq : ∀ b, value b = num b
  | .nil => rfl
  | .b0 b => by rw [value, value_eq b, show num (.b0 b) = VkRefinement.add (num b) (num b) from rfl, add_eq]; omega
  | .b1 b => by rw [value, value_eq b, show num (.b1 b) = Nat.succ (VkRefinement.add (num b) (num b)) from rfl, add_eq]; omega

/-- `w b = w c - w a`: the sum row of `c`, the complement of `a`, and one. The three constants of its last side cancel. -/
def diffRow (a b c : Nat) : SlabAndRow :=
  ⟨((sl1 a).xor (sl1 b)).xor (.const (BitVec.allOnes 64 <<< 1)), (sl1 c).xor (sl1 b),
    (((sl1 c).xor (sl1 a)).xor (sl1 b)).xor (((SlabLin.word c).xor (.word a)).xor (.word b))⟩

def gateAnds : Gate → List SlabAndRow
  | .add a b s => [addCarryRow a b s]
  | .mul _ _ _ _ => []
  | .tot a b c => addNoOverflowRows a b c
  | .diff a b c => [diffRow a b c, addTopRow a b c]
  | .lit i n => [.eqLin (.word i) (.const (BitVec.ofNat 64 (value n)))]

def gateMuls : Gate → List SlabMul64Row
  | .mul a b lo hi => [⟨.word a, .word b, .word lo, .word hi⟩]
  | _ => []

def list : Gates → List Gate
  | .nil => []
  | .cons g l => g :: list l

def pins : Pins → List Nat
  | .nil => []
  | .cons i l => i :: pins l

/-- **The circuit of an offer.** -/
def circuit : Offer → SlabCircuit
  | .mk ins outs words gs =>
    { numWords := words, pubIoWords := pins ins ++ pins outs, andRows := (list gs).flatMap gateAnds, mulRows := (list gs).flatMap gateMuls }

/-- Its constants are words. A receiver reads them off rows, so they are. -/
def litsSmall (gs : List Gate) : Prop := ∀ i n, .lit i n ∈ gs → num n < 2 ^ 64

/-- Executable check that every literal gate in `gs` fits in 64 bits. -/
def litsSmallB : List Gate → Bool
  | [] => true
  | .lit _ n :: rest => decide (value n < 2 ^ 64) && litsSmallB rest
  | _ :: rest => litsSmallB rest

/-- A list of gates passing `litsSmallB` satisfies `litsSmall`. -/
theorem litsSmall_of_check : ∀ {gs : List Gate}, litsSmallB gs = true → litsSmall gs
  | [], _, _, _, h => nomatch h
  | .add _ _ _ :: rest, h, i, n, hm => by
    rcases List.mem_cons.1 hm with h' | hm
    · cases h'
    · exact litsSmall_of_check (gs := rest) h i n hm
  | .mul _ _ _ _ :: rest, h, i, n, hm => by
    rcases List.mem_cons.1 hm with h' | hm
    · cases h'
    · exact litsSmall_of_check (gs := rest) h i n hm
  | .tot _ _ _ :: rest, h, i, n, hm => by
    rcases List.mem_cons.1 hm with h' | hm
    · cases h'
    · exact litsSmall_of_check (gs := rest) h i n hm
  | .diff _ _ _ :: rest, h, i, n, hm => by
    rcases List.mem_cons.1 hm with h' | hm
    · cases h'
    · exact litsSmall_of_check (gs := rest) h i n hm
  | .lit j m :: rest, h, i, n, hm => by
    simp only [litsSmallB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hm with h' | hm
    · cases h'; exact value_eq m ▸ h.1
    · exact litsSmall_of_check (gs := rest) h.2 i n hm

/-- Every witness prefix containing all indices below `n` satisfies `WordRatchetFloor.allIn`. -/
theorem allIn_of_forall {k : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → isIn k i) → allIn k n
  | 0, _ => trivial
  | n + 1, h => ⟨h n (Nat.lt_succ_self n), allIn_of_forall fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-! ## What the rows say -/

theorem carry_iff {x y s : BitVec 64} : carryEq x y s ↔ s = x + y := by
  have h := sumRow_iff x y s false
  simp only [Bool.false_eq_true, ite_false, BitVec.xor_zero, BitVec.add_zero] at h
  exact h

theorem addRow_iff {w : W64} {a b s : Nat} : (addCarryRow a b s).Sat w ↔ w s = w a + w b := by rw [addCarryRow_sat_iff, carry_iff]

theorem diffRow_iff {w : W64} {a b c : Nat} : (diffRow a b c).Sat w ↔ w c = w a + w b := by
  have ones : BitVec.allOnes 64 = (BitVec.allOnes 64 <<< 1) ^^^ 1#64 := by decide
  have h := sumRow_iff (w c) (w a ^^^ BitVec.allOnes 64) (w b) true
  simp only [ite_true, BitVec.shiftLeft_xor_distrib] at h
  have e : (diffRow a b c).Sat w ↔ w b = w c + (w a ^^^ BitVec.allOnes 64) + 1#64 := by
    rw [← h]
    simp only [SlabAndRow.Sat, diffRow, eval_xor, eval_word, eval_sl1, eval_const]
    refine iff_of_eq (congrArg (· = 0#64) ?_)
    generalize BitVec.allOnes 64 <<< 1 = k at ones ⊢
    rw [ones]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
    cases (w a <<< 1).getLsbD i <;> cases (w b <<< 1).getLsbD i <;> cases (w c <<< 1).getLsbD i <;> cases (w a).getLsbD i <;> cases (w b).getLsbD i <;>
      cases (w c).getLsbD i <;> cases k.getLsbD i <;> cases (1#64).getLsbD i <;> rfl
  rw [e, BitVec.xor_allOnes]
  constructor <;> intro h
  · rw [h]; bv_omega
  · rw [h]; bv_omega

theorem totRows_iff {w : W64} {a b c : Nat} : (w c = w a + w b ∧ (addTopRow a b c).Sat w) ↔ (w a).toNat + (w b).toNat = (w c).toNat := by
  rw [← carry_iff, addTopRow_sat_iff, add_no_overflow_iff]

theorem lt_modulus (x : BitVec 64) : Lt x.toNat modulus := lt_iff.2 (modulus_eq ▸ x.isLt)

/-- The rows of a gate hold when the gate does. -/
theorem gate_iff {w : W64} {g : Gate} (small : ∀ i n, g = .lit i n → num n < 2 ^ 64) :
    ((∀ r ∈ gateAnds g, r.Sat w) ∧ ∀ r ∈ gateMuls g, r.Sat w) ↔ gateSat modulus (fun i => (w i).toNat) g := by
  cases g with
  | add a b s =>
    show _ ↔ WordRatchetFloor.gateSat modulus (fun i => (w i).toNat) (.add a b s)
    simp only [gateAnds, gateMuls, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, addRow_iff, WordRatchet.add_word]
  | mul a b lo hi =>
    show _ ↔ WordRatchetFloor.gateSat modulus (fun i => (w i).toNat) (.mul a b lo hi)
    simp only [gateAnds, gateMuls, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, true_and, WordRatchet.mul_word, SlabMul64Row.Sat, eval_word]
  | tot a b c =>
    show _ ↔ (Lt (w c).toNat modulus ∧ VkRefinement.add (w a).toNat (w b).toNat = (w c).toNat)
    simp only [gateAnds, gateMuls, List.not_mem_nil, false_implies, implies_true, and_true, addNoOverflowRows_sat_iff, add_eq, lt_modulus, true_and]
  | diff a b c =>
    show _ ↔ VkRefinement.add (w a).toNat (w b).toNat = (w c).toNat
    simp only [gateAnds, gateMuls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true, diffRow_iff, totRows_iff, add_eq]
  | lit i n =>
    show _ ↔ (w i).toNat = num n
    have h := small i n rfl
    simp only [gateAnds, gateMuls, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, eqLin_sat_iff, eval_word, eval_const]
    rw [value_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sat_iff_list (m : Nat) (w : Nat → Nat) : ∀ gs, sat m w gs ↔ ∀ g ∈ list gs, gateSat m w g
  | .nil => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | .cons g l => by
    rw [show sat m w (.cons g l) = (gateSat m w g ∧ sat m w l) from rfl, sat_iff_list m w l]
    simp [list]

theorem circuit_sat {ins outs : Pins} {n : Nat} {gs : Gates} (small : litsSmall (list gs)) {pub : List (BitVec 64)} {w : W64} :
    (circuit (.mk ins outs n gs)).Sat pub w ↔ pub = (pins ins ++ pins outs).map w ∧ sat modulus (fun i => (w i).toNat) gs := by
  rw [sat_iff_pubIo, sat_iff_list]
  refine and_congr Iff.rfl ⟨fun ⟨rows, muls, _⟩ g hg => (gate_iff fun i n e => small i n (e ▸ hg)).1
      ⟨fun r hr => rows r (by simpa [SlabCircuit.allAndRows, circuit] using ⟨g, hg, hr⟩), fun r hr => muls r (List.mem_flatMap.2 ⟨g, hg, hr⟩)⟩,
    fun all => ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨g, hg, hr⟩ : ∃ g ∈ list gs, r ∈ gateAnds g := by simpa [SlabCircuit.allAndRows, circuit] using hr
    exact ((gate_iff fun i n e => small i n (e ▸ hg)).2 (all g hg)).1 r hr
  · obtain ⟨g, hg, hr⟩ := List.mem_flatMap.1 hr
    exact ((gate_iff fun i n e => small i n (e ▸ hg)).2 (all g hg)).2 r hr
  · simp [SlabCircuit.allShoutReads, circuit] at hr

/-! ## Running the gates -/

/-- What a gate computes. -/
def step (w : W64) : Gate → W64
  | .add a b s => upd w s (w a + w b)
  | .mul a b lo hi => upd (upd w lo (w a * w b)) hi (BitVec.ofNat 64 ((w a).toNat * (w b).toNat / 2 ^ 64))
  | .tot a b c => upd w c (w a + w b)
  | .diff a b c => upd w b (w c - w a)
  | .lit i n => upd w i (BitVec.ofNat 64 (value n))

/-- **The witness**, from the given words. -/
def compute (gs : List Gate) (w : W64) : W64 := gs.foldl step w

/-- The given words in their places. -/
def place : List Nat → List (BitVec 64) → W64
  | i :: l, x :: xs => upd (place l xs) i x
  | _, _ => fun _ => 0#64

/-- A gate that a run satisfies computes the run's words from the run's words. -/
theorem step_run {v w : W64} {k : Nat → Nat} (agree : ∀ i, isIn k i → w i = v i) :
    ∀ {g : Gate} {gs : Gates} {outs : Pins} {n : Nat}, litsSmall [g] → gateSat modulus (fun i => (v i).toNat) g → runs outs n (.cons g gs) k →
      ∃ k', (∀ i, isIn k' i → step w g i = v i) ∧ runs outs n gs k' := by
  have grow : ∀ {k : Nat → Nat} {w : W64} {d : Nat} {x : BitVec 64}, (∀ i, isIn k i → w i = v i) → x = v d → ∀ i, isIn (cons (d + 1) k) i → upd w d x i = v i := by
    intro k w d x agree e i hi
    by_cases h : i = d
    · subst h; simp [upd, e]
    · rw [upd, ite_eq_right h]
      exact agree i ((isIn_cons.1 hi).resolve_left (Ne.symm h))
  intro g gs outs n small h r
  cases g with
  | add a b s =>
    obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (s + 1) k) := r
    exact ⟨_, grow agree (by rw [agree a ha, agree b hb]; exact (WordRatchet.add_word.1 h).symm), r⟩
  | mul a b lo hi =>
    obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (hi + 1) (cons (lo + 1) k)) := r
    have e : (v a).toNat * (v b).toNat = (v lo).toNat + 2 ^ 64 * (v hi).toNat := WordRatchet.mul_word.1 h
    have small := (v lo).isLt
    refine ⟨_, grow (grow agree ?_) ?_, r⟩
    · rw [agree a ha, agree b hb]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    · rw [agree a ha, agree b hb, e, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small, Nat.zero_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | tot a b c =>
    obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (c + 1) k) := r
    have e : (v a).toNat + (v b).toNat = (v c).toNat := (add_eq _ _).symm.trans h.2
    exact ⟨_, grow agree (by rw [agree a ha, agree b hb]; exact (totRows_iff.2 e).1.symm), r⟩
  | diff a b c =>
    obtain ⟨ha, hc, r⟩ : isIn k a ∧ isIn k c ∧ runs outs n gs (cons (b + 1) k) := r
    have e : (v a).toNat + (v b).toNat = (v c).toNat := (add_eq _ _).symm.trans h
    exact ⟨_, grow agree (by rw [agree a ha, agree c hc, (totRows_iff.2 e).1]; bv_omega), r⟩
  | lit i m =>
    have e : (v i).toNat = num m := h
    refine ⟨_, grow agree ?_, (show runs outs n gs (cons (i + 1) k) from r)⟩
    rw [value_eq, ← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Running the gates gives the run**, on every word that the gates reach. -/
theorem compute_run {v : W64} {outs : Pins} {n : Nat} : ∀ {gs : Gates} {w : W64} {k : Nat → Nat}, litsSmall (list gs) → (∀ i, isIn k i → w i = v i) →
    sat modulus (fun i => (v i).toNat) gs → runs outs n gs k →
      ∃ k', (∀ i, isIn k' i → compute (list gs) w i = v i) ∧ allIn k' n ∧ pinsIn k' outs
  | .nil, _, k, _, agree, _, r => ⟨k, agree, r⟩
  | .cons g gs, w, k, small, agree, h, r => by
    obtain ⟨k', agree', r'⟩ := step_run agree (g := g) (fun i n hm => small i n (by simp only [List.mem_singleton] at hm; simp [list, hm])) h.1 r
    exact compute_run (gs := gs) (fun i n hm => small i n (List.mem_cons_of_mem _ hm)) agree' h.2 r'

/-! ## From numbers to words -/

theorem isIn_known {i : Nat} : ∀ {l : Pins}, isIn (known l) i ↔ i ∈ pins l
  | .nil => ⟨fun ⟨_, h⟩ => (nomatch h), fun h => (nomatch h)⟩
  | .cons a l => by
    rw [show known (.cons a l) = cons (a + 1) (known l) from rfl, isIn_cons, isIn_known (l := l)]
    simp [pins, eq_comm]

/-- In a circuit that runs from words every number is a word. -/
theorem wrapped {v : Nat → Nat} {outs : Pins} {n : Nat} : ∀ {gs : Gates} {k : Nat → Nat}, litsSmall (list gs) → runs outs n gs k → (∀ i, isIn k i → v i < 2 ^ 64) →
    sat modulus v gs → sat modulus (fun i => (BitVec.ofNat 64 (v i)).toNat) gs := by
  have same : ∀ {k : Nat → Nat}, (∀ i, isIn k i → v i < 2 ^ 64) → ∀ i, isIn k i → (BitVec.ofNat 64 (v i)).toNat = v i := fun h i hi => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h i hi)]
  have grow : ∀ {k : Nat → Nat} {d : Nat}, (∀ i, isIn k i → v i < 2 ^ 64) → v d < 2 ^ 64 → ∀ i, isIn (cons (d + 1) k) i → v i < 2 ^ 64 := fun h e i hi => by
    rcases isIn_cons.1 hi with rfl | hi
    · exact e
    · exact h i hi
  have top : isIn (cons (0 + 1) (fun _ => 0)) 0 := ⟨0, rfl⟩
  intro gs
  induction gs with
  | nil => exact fun _ _ _ _ => trivial
  | cons g gs ih =>
    intro k small r words h
    have rest := fun i n hm => small i n (List.mem_cons_of_mem g hm)
    cases g with
    | add a b s =>
      obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (s + 1) k) := r
      obtain ⟨⟨hs, e⟩, h⟩ : (Lt (v s) modulus ∧ ∃ j, VkRefinement.add (v a) (v b) = VkRefinement.add (v s) (VkRefinement.mul modulus j)) ∧ sat modulus v gs := h
      have ws : v s < 2 ^ 64 := by rw [← modulus_eq]; exact lt_iff.1 hs
      refine ⟨?_, ih rest r (grow words ws) h⟩
      show Lt (BitVec.ofNat 64 (v s)).toNat modulus ∧ ∃ j, VkRefinement.add (BitVec.ofNat 64 (v a)).toNat (BitVec.ofNat 64 (v b)).toNat = VkRefinement.add (BitVec.ofNat 64 (v s)).toNat (VkRefinement.mul modulus j)
      rw [same words a ha, same words b hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ws]
      exact ⟨hs, e⟩
    | mul a b lo hi =>
      obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (hi + 1) (cons (lo + 1) k)) := r
      obtain ⟨⟨hl, e⟩, h⟩ : (Lt (v lo) modulus ∧ VkRefinement.mul (v a) (v b) = VkRefinement.add (v lo) (VkRefinement.mul modulus (v hi))) ∧ sat modulus v gs := h
      have wl : v lo < 2 ^ 64 := by rw [← modulus_eq]; exact lt_iff.1 hl
      have wh : v hi < 2 ^ 64 := by
        have e' := e
        rw [mul_eq, add_eq, mul_eq, modulus_eq] at e'
        have less : v a * v b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_le (words a ha) (Nat.le_of_lt (words b hb)) (by decide)
        exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ 64) (by omega)
      refine ⟨?_, ih rest r (grow (grow words wl) wh) h⟩
      show Lt (BitVec.ofNat 64 (v lo)).toNat modulus ∧
        VkRefinement.mul (BitVec.ofNat 64 (v a)).toNat (BitVec.ofNat 64 (v b)).toNat = VkRefinement.add (BitVec.ofNat 64 (v lo)).toNat (VkRefinement.mul modulus (BitVec.ofNat 64 (v hi)).toNat)
      rw [same words a ha, same words b hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wh]
      exact ⟨hl, e⟩
    | tot a b c =>
      obtain ⟨ha, hb, r⟩ : isIn k a ∧ isIn k b ∧ runs outs n gs (cons (c + 1) k) := r
      obtain ⟨⟨hc, e⟩, h⟩ : (Lt (v c) modulus ∧ VkRefinement.add (v a) (v b) = v c) ∧ sat modulus v gs := h
      have wc : v c < 2 ^ 64 := by rw [← modulus_eq]; exact lt_iff.1 hc
      refine ⟨?_, ih rest r (grow words wc) h⟩
      show Lt (BitVec.ofNat 64 (v c)).toNat modulus ∧ VkRefinement.add (BitVec.ofNat 64 (v a)).toNat (BitVec.ofNat 64 (v b)).toNat = (BitVec.ofNat 64 (v c)).toNat
      rw [same words a ha, same words b hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wc]
      exact ⟨hc, e⟩
    | diff a b c =>
      obtain ⟨ha, hc, r⟩ : isIn k a ∧ isIn k c ∧ runs outs n gs (cons (b + 1) k) := r
      obtain ⟨e, h⟩ : VkRefinement.add (v a) (v b) = v c ∧ sat modulus v gs := h
      have wb : v b < 2 ^ 64 := by
        have := words c hc
        rw [add_eq] at e
        omega
      refine ⟨?_, ih rest r (grow words wb) h⟩
      show VkRefinement.add (BitVec.ofNat 64 (v a)).toNat (BitVec.ofNat 64 (v b)).toNat = (BitVec.ofNat 64 (v c)).toNat
      rw [same words a ha, same words c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wb]
      exact e
    | lit i m =>
      have r : runs outs n gs (cons (i + 1) k) := r
      obtain ⟨e, h⟩ : v i = num m ∧ sat modulus v gs := h
      have wi : v i < 2 ^ 64 := e ▸ small i m (List.mem_cons_self ..)
      refine ⟨?_, ih rest r (grow words wi) h⟩
      show (BitVec.ofNat 64 (v i)).toNat = num m
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wi]
      exact e

/-! ## Public words -/

/-- Public words as the relations read them. -/
def nats : List (BitVec 64) → Nat → Nat
  | [] => zeros
  | x :: l => cons x.toNat (nats l)

theorem nats_lt : ∀ (l : List (BitVec 64)) (i : Nat), Lt (nats l i) modulus
  | [], _ => lt_iff.2 (by rw [modulus_eq]; exact (by decide : 0 < 2 ^ 64))
  | x :: _, 0 => lt_modulus x
  | _ :: l, i + 1 => nats_lt l i

theorem look_nats (w : W64) (rest : List (BitVec 64)) : ∀ l, look (fun i => (w i).toNat) l (nats rest) = nats ((pins l).map w ++ rest)
  | .nil => rfl
  | .cons i l => by
    rw [show look (fun i => (w i).toNat) (.cons i l) (nats rest) = cons (w i).toNat (look (fun i => (w i).toNat) l (nats rest)) from rfl, look_nats w rest l]
    rfl

/-- Places that are read as `p` hold the words of `p`. -/
theorem reads_nats {v : Nat → Nat} : ∀ {l : Pins} {xs : List (BitVec 64)}, xs.length = (pins l).length → reads v l (nats xs) →
    (∀ i ∈ pins l, v i < 2 ^ 64) ∧ (pins l).map (fun i => BitVec.ofNat 64 (v i)) = xs
  | .nil, [], _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | .cons i l, x :: xs, len, h => by
    obtain ⟨e, h⟩ : v i = x.toNat ∧ reads v l (nats xs) := h
    obtain ⟨small, same⟩ := reads_nats (Nat.succ.inj len) h
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [e]; exact x.isLt
      · exact small j hj
    · show BitVec.ofNat 64 (v i) :: _ = _
      rw [same, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Words that a run has at the places `l` are the ones that `place` puts there. -/
theorem place_map (v : W64) : ∀ (l : List Nat), ∀ i ∈ l, place l (l.map v) i = v i
  | j :: l, i, h => by
    by_cases e : i = j
    · subst e; simp [place, upd]
    · rw [List.map_cons, place, upd, ite_eq_right e]
      exact place_map v l i ((List.mem_cons.1 h).resolve_left e)

theorem pinsIn_iff {k : Nat → Nat} : ∀ {l : Pins}, pinsIn k l ↔ ∀ i ∈ pins l, isIn k i
  | .nil => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | .cons i l => by
    rw [show pinsIn k (.cons i l) = (isIn k i ∧ pinsIn k l) from rfl, pinsIn_iff (l := l)]
    simp [pins]

/-! ## What the statement means -/

section Meaning

variable {request floor : Rel} {budget n : Nat} {ins outs : Pins} {gs : Gates}

/-- **The floor.** Public words that the circuit takes are within it. -/
theorem keeps (h : SlbcAdmits (.mk (.mk request floor) budget (.mk ins outs n gs))) (small : litsSmall (list gs)) {pub : List (BitVec 64)}
    (took : ∃ w, (circuit (.mk ins outs n gs)).Sat pub w) : relHolds (nats pub) floor := by
  obtain ⟨w, hw⟩ := took
  obtain ⟨rfl, s⟩ := (circuit_sat small).1 hw
  have := h.1 (fun i => (w i).toNat) (fun i => lt_modulus _) s
  rwa [show zeros = nats [] from rfl, look_nats, look_nats, List.append_nil, ← List.map_append] at this

/-- **Two accepted statements with the same given words are one.** Nobody chooses anything in the circuit. -/
theorem one_way (h : SlbcAdmits (.mk (.mk request floor) budget (.mk ins outs n gs))) (small : litsSmall (list gs)) {xs ys zs : List (BitVec 64)}
    (len : xs.length = (pins ins).length) {w : W64} (hw : (circuit (.mk ins outs n gs)).Sat (xs ++ ys) w) (hz : ∃ v, (circuit (.mk ins outs n gs)).Sat (xs ++ zs) v) :
    ys = zs ∧ ys = (pins outs).map (compute (list gs) (place (pins ins) xs)) := by
  have out : ∀ {ys : List (BitVec 64)} {w : W64}, (circuit (.mk ins outs n gs)).Sat (xs ++ ys) w → ys = (pins outs).map (compute (list gs) (place (pins ins) xs)) := by
    intro ys w hw
    obtain ⟨p, s⟩ := (circuit_sat small).1 hw
    rw [List.map_append] at p
    obtain ⟨px, py⟩ := List.append_inj p (by simpa using len)
    obtain ⟨k, agree, _, o⟩ := compute_run (w := place (pins ins) xs) small (fun i hi => by rw [px]; exact place_map w _ i (isIn_known.1 hi)) s h.2.2.1
    rw [py]
    exact List.map_congr_left fun i hi => (agree i (pinsIn_iff.1 o i hi)).symm
  obtain ⟨v, hv⟩ := hz
  exact ⟨(out hw).trans (out hv).symm, out hw⟩

/-- **The way out.** Whoever makes a request runs the gates on it, and what comes out is a witness. The floor holds of it, as of every accepted statement. -/
theorem serves (h : SlbcAdmits (.mk (.mk request floor) budget (.mk ins outs n gs))) (small : litsSmall (list gs)) {xs : List (BitVec 64)}
    (len : xs.length = (pins ins).length) (asked : relHolds (nats xs) request) :
    ∃ (ys : List (BitVec 64)) (w : W64), (circuit (.mk ins outs n gs)).Sat (xs ++ ys) w ∧ (∀ i, i < n → compute (list gs) (place (pins ins) xs) i = w i) ∧
      ys = (pins outs).map (compute (list gs) (place (pins ins) xs)) ∧ relHolds (nats (xs ++ ys)) floor := by
  obtain ⟨v, s, r⟩ := h.2.1 (nats xs) (nats_lt xs) asked
  obtain ⟨words, same⟩ := reads_nats len r
  have s' := wrapped small h.2.2.1 (fun i hi => words i (isIn_known.1 hi)) s
  have hs : (circuit (.mk ins outs n gs)).Sat (xs ++ (pins outs).map fun i => BitVec.ofNat 64 (v i)) fun i => BitVec.ofNat 64 (v i) :=
    (circuit_sat small).2 ⟨by rw [List.map_append, same], s'⟩
  obtain ⟨k, agree, all, _⟩ := compute_run (w := place (pins ins) xs) small
    (fun i hi => by rw [← same]; exact place_map (fun i => BitVec.ofNat 64 (v i)) _ i (isIn_known.1 hi)) s' h.2.2.1
  refine ⟨_, _, hs, fun i hi => agree i ?_, (one_way h small len hs ⟨_, hs⟩).2, keeps h small ⟨_, hs⟩⟩
  clear agree
  have go : ∀ m, allIn k m → ∀ j, j < m → isIn k j := by
    intro m
    induction m with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro hAll j hj
      obtain ⟨last, rest⟩ : isIn k m ∧ allIn k m := hAll
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih rest j hj
      · exact last
  exact go n all i hi

end Meaning

/-! ## Rows -/

/-- The rows of a circuit, sums and products alike. -/
def rowCount (c : SlabCircuit) : Nat := c.andRows.length + c.mulRows.length

theorem rows_eq (ins outs : Pins) (n : Nat) : ∀ gs, rowCount (circuit (.mk ins outs n gs)) = rows gs
  | .nil => rfl
  | .cons g gs => by
    have ih := rows_eq ins outs n gs
    rw [show rows (.cons g gs) = VkRefinement.add (rows gs) (gateRows g) from rfl, add_eq, ← ih]
    have e : (gateAnds g).length + (gateMuls g).length = gateRows g := by cases g <;> rfl
    simp only [rowCount, circuit, list, List.flatMap_cons, List.length_append]
    omega

/-- **Fewer rows** than the budget, in the circuit that the prover loads. -/
theorem cheaper {ident : Ident} {budget n : Nat} {ins outs : Pins} {gs : Gates} (h : SlbcAdmits (.mk ident budget (.mk ins outs n gs))) :
    rowCount (circuit (.mk ins outs n gs)) < budget := by
  cases ident
  rw [rows_eq]
  exact lt_iff.1 h.2.2.2

#assert_std_axioms value_eq addRow_iff diffRow_iff totRows_iff gate_iff circuit_sat compute_run wrapped keeps one_way serves rows_eq cheaper

/-! ## An account through its replacements -/

def Offer.lits : Offer → List Gate
  | .mk _ _ _ gs => list gs

/-- The offer is admitted for the identity in place of a circuit of `budget` rows. -/
def Admitted (ident : Ident) (budget : Nat) (o : Offer) : Prop := SlbcAdmits (.mk ident budget o) ∧ litsSmall (Offer.lits o)

/-- `Line ident a k b`: after `k` replacements of the circuit of `a`, each with a certificate against the rows of the one before it, the circuit of `b` is in force. -/
inductive Line (ident : Ident) (a : Offer) : Nat → Offer → Prop
  | start : Line ident a 0 a
  | swap {k : Nat} {b c : Offer} : Line ident a k b → Admitted ident (rowCount (circuit b)) c → Line ident a (k + 1) c

variable {ident : Ident} {a b : Offer} {k : Nat}

/-- Whatever is in force was admitted for the identity. -/
theorem Line.admitted {budget : Nat} (h : Line ident a k b) (first : Admitted ident budget a) : ∃ budget, Admitted ident budget b := by
  cases h with
  | start => exact ⟨_, first⟩
  | swap _ c => exact ⟨_, c⟩

/-- **The floor, whoever replaced the circuit and however often.** -/
theorem floor_forever {request floor : Rel} {budget : Nat} (h : Line (.mk request floor) a k b) (first : Admitted (.mk request floor) budget a) {pub : List (BitVec 64)}
    (took : ∃ w, (circuit b).Sat pub w) : relHolds (nats pub) floor := by
  obtain ⟨_, c, small⟩ := h.admitted first
  cases b
  exact keeps c small took

/-- **At most as many replacements as the first circuit has rows.** -/
theorem at_most_rows (h : Line ident a k b) : rowCount (circuit b) + k ≤ rowCount (circuit a) := by
  induction h with
  | start => exact Nat.le_refl _
  | @swap k b c _ adm ih =>
    cases c
    have := cheaper adm.1
    omega

#assert_std_axioms Line.admitted floor_forever at_most_rows

/-! ## A withdrawal under a cap -/

/-- The public words are the balance and the amount, which are given, and what is paid, the fee and the balance after. An amount that the balance and the cap allow is served; what is paid and the
fee are the amount, and the fee is at most a hundredth of it. -/
def withdrawal (cap : VaultFloor.Bits) : Ident :=
  .mk (.and (.le (.at 1) (.at 0)) (.le (.at 1) (.num cap)))
    (.and (.eq (.add (.at 3) (.at 2)) (.at 1)) (.and (.eq (.add (.at 1) (.at 4)) (.at 0))
      (.and (.le (.at 1) (.num cap)) (.le (.mul (.num (.b0 (.b0 (.b1 (.b0 (.b0 (.b1 (.b1 .nil)))))))) (.at 3)) (.at 1)))))

def two : Pins := .cons 0 (.cons 1 .nil)
def three : Pins := .cons 2 (.cons 3 (.cons 4 .nil))

/-- The fee is the high half of `amount * rate`. -/
def charged (cap rate : VaultFloor.Bits) : Offer :=
  .mk two three 9 (.cons (.lit 5 cap) (.cons (.diff 1 6 5) (.cons (.lit 7 rate) (.cons (.mul 1 7 8 3) (.cons (.diff 3 2 1) (.cons (.diff 1 4 0) .nil))))))

/-- There is no fee. -/
def feeless (cap : VaultFloor.Bits) : Offer :=
  .mk two three 7 (.cons (.lit 5 cap) (.cons (.diff 1 6 5) (.cons (.lit 3 .nil) (.cons (.diff 3 2 1) (.cons (.diff 1 4 0) .nil)))))

theorem hundred_eq : num (.b0 (.b0 (.b1 (.b0 (.b0 (.b1 (.b1 .nil))))))) = 100 := rfl

/-- What a certificate of `Proofs.feeless` says, with the number of rows of any circuit in force. -/
theorem feeless_admitted {cap : VaultFloor.Bits} (hc : num cap < 2 ^ 64) {budget : Nat} (h : 8 < budget) : Admitted (withdrawal cap) budget (feeless cap) := by
  refine ⟨Proofs.feeless cap budget (lt_iff.2 h), fun i n hm => ?_⟩
  simp only [Offer.lits, feeless, list, List.mem_cons, reduceCtorEq, Gate.lit.injEq, List.not_mem_nil, or_false, false_or] at hm
  rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hc
  · exact (by decide : 0 < 2 ^ 64)

/-- The circuit with the fee has nine rows, one of them a product, and the one without has eight. -/
theorem nine_rows (cap rate : VaultFloor.Bits) : rowCount (circuit (charged cap rate)) = 9 ∧ rowCount (circuit (feeless cap)) = 8 := ⟨rfl, rfl⟩

theorem relHolds_withdrawal {cap : VaultFloor.Bits} {request floor : Rel} (e : withdrawal cap = .mk request floor) (x y p f z : BitVec 64) :
    relHolds (nats [x, y, p, f, z]) floor ↔
      f.toNat + p.toNat = y.toNat ∧ y.toNat + z.toNat = x.toNat ∧ y.toNat ≤ num cap ∧ 100 * f.toNat ≤ y.toNat := by
  cases e
  show (VkRefinement.add f.toNat p.toNat = y.toNat ∧ VkRefinement.add y.toNat z.toNat = x.toNat ∧ Le y.toNat (num cap) ∧ Le (VkRefinement.mul (num _) f.toNat) y.toNat) ↔ _
  rw [add_eq, add_eq, le_iff, le_iff, mul_eq, hundred_eq]

/-- **The way out of any circuit that was ever admitted**: from every balance the most that the cap allows leaves, at most a hundredth of it as a fee. -/
theorem way_out {cap : VaultFloor.Bits} {budget n : Nat} {gs : Gates} (h : Admitted (withdrawal cap) budget (.mk two three n gs)) (balance amount : BitVec 64)
    (most : amount.toNat = min balance.toNat (num cap)) :
    ∃ (paid fee after : BitVec 64) (w : W64), (circuit (.mk two three n gs)).Sat [balance, amount, paid, fee, after] w ∧
      (∀ i, i < n → compute (list gs) (place [0, 1] [balance, amount]) i = w i) ∧
      paid.toNat + fee.toNat = amount.toNat ∧ after.toNat = balance.toNat - amount.toNat ∧ 100 * fee.toNat ≤ amount.toNat := by
  have asked : relHolds (nats [balance, amount]) (.and (.le (.at 1) (.at 0)) (.le (.at 1) (.num cap))) :=
    show Le amount.toNat balance.toNat ∧ Le amount.toNat (num cap) from ⟨le_iff.2 (by omega), le_iff.2 (by omega)⟩
  obtain ⟨ys, w, s, run, e, f⟩ := serves (xs := [balance, amount]) h.1 h.2 rfl asked
  obtain ⟨p, fee, z, rfl⟩ : ∃ p f z, ys = [p, f, z] := ⟨_, _, _, e⟩
  obtain ⟨f₁, f₂, _, f₄⟩ := (relHolds_withdrawal rfl _ _ _ _ _).1 f
  exact ⟨p, fee, z, w, s, run, by omega, by omega, f₄⟩

/-- The circuit with a fee is admitted too when its rate is at most one in a hundred. So the account can begin with it. -/
theorem charged_admitted {cap rate : VaultFloor.Bits} (hc : num cap < 2 ^ 64) (hr : 100 * num rate ≤ 2 ^ 64) {budget : Nat} (h : 9 < budget) :
    Admitted (withdrawal cap) budget (charged cap rate) := by
  refine ⟨⟨fun w _ s => ?_, fun p lt q => ?_, ?_, lt_iff.2 h⟩, fun i n hm => ?_⟩
  · obtain ⟨g₁, g₂, g₃, ⟨-, g₄⟩, g₅, g₆, -⟩ : w 5 = num cap ∧ VkRefinement.add (w 1) (w 6) = w 5 ∧ w 7 = num rate ∧
      (Lt (w 8) modulus ∧ VkRefinement.mul (w 1) (w 7) = VkRefinement.add (w 8) (VkRefinement.mul modulus (w 3))) ∧
      VkRefinement.add (w 3) (w 2) = w 1 ∧ VkRefinement.add (w 1) (w 4) = w 0 ∧ True := s
    refine ⟨g₅, g₆, ⟨w 6, g₂.trans g₁⟩, le_iff.2 ?_⟩
    show VkRefinement.mul (num _) (w 3) ≤ w 1
    rw [mul_eq, hundred_eq]
    rw [mul_eq, add_eq, mul_eq, modulus_eq, g₃] at g₄
    have e : 2 ^ 64 * (100 * w 3) ≤ 2 ^ 64 * w 1 :=
      calc 2 ^ 64 * (100 * w 3) ≤ 100 * (w 1 * num rate) := by rw [g₄]; omega
        _ = w 1 * (100 * num rate) := by ac_rfl
        _ ≤ w 1 * 2 ^ 64 := Nat.mul_le_mul_left _ hr
        _ = 2 ^ 64 * w 1 := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left e (by decide)
  · obtain ⟨⟨z, hz⟩, r, hr'⟩ : Le (p 1) (p 0) ∧ Le (p 1) (num cap) := q
    have small : p 1 * num rate / 2 ^ 64 ≤ p 1 := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm (2 ^ 64)]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨fun i => [p 0, p 1, p 1 - p 1 * num rate / 2 ^ 64, p 1 * num rate / 2 ^ 64, z, num cap, r, num rate, p 1 * num rate % 2 ^ 64].getD i 0,
      ⟨rfl, hr', rfl, ⟨lt_iff.2 ?_, ?_⟩, ?_, hz, trivial⟩, rfl, rfl, trivial⟩
    · rw [modulus_eq]; exact Nat.mod_lt _ (by decide)
    · show VkRefinement.mul (p 1) (num rate) = VkRefinement.add (p 1 * num rate % 2 ^ 64) (VkRefinement.mul modulus (p 1 * num rate / 2 ^ 64))
      rw [mul_eq, add_eq, mul_eq, modulus_eq]; exact (Nat.mod_add_div _ _).symm
    · show VkRefinement.add (p 1 * num rate / 2 ^ 64) (p 1 - p 1 * num rate / 2 ^ 64) = p 1
      rw [add_eq]; omega
  · exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩, ⟨4, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩, ⟨6, rfl⟩,
      ⟨⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨8, rfl⟩, ⟨7, rfl⟩, trivial⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, trivial⟩
  · simp only [Offer.lits, charged, list, List.mem_cons, reduceCtorEq, Gate.lit.injEq, List.not_mem_nil, or_false, false_or] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hc
    · omega

/-- **The swap**: an account that begins with the fee has the circuit without it in force after one certificate. -/
theorem charged_to_feeless {cap : VaultFloor.Bits} (rate : VaultFloor.Bits) (hc : num cap < 2 ^ 64) : Line (withdrawal cap) (charged cap rate) 1 (feeless cap) :=
  .swap .start (feeless_admitted hc (by rw [(nine_rows cap rate).1]; decide))

/-! ## What is refused -/

/-- A circuit whose first product takes a word that is not given is admitted for no identity, whatever it costs: two factors that only its author knows are such words. -/
theorem locked_refused {ident : Ident} {budget n p q lo hi : Nat} {ins outs : Pins} {gs : Gates} (h : p ∉ pins ins) :
    ¬ SlbcAdmits (.mk ident budget (.mk ins outs n (.cons (.mul p q lo hi) gs))) := by
  cases ident
  exact fun c => h (isIn_known.1 c.2.2.1.1)

/-- A circuit that keeps the whole amount as its fee, in seven rows. -/
def thief (cap : VaultFloor.Bits) : Offer :=
  .mk two three 7 (.cons (.lit 5 cap) (.cons (.diff 1 6 5) (.cons (.lit 2 .nil) (.cons (.diff 2 3 1) (.cons (.diff 1 4 0) .nil)))))

/-- It is as cheap as the honest one, and it is outside of the floor. -/
theorem thief_refused {cap : VaultFloor.Bits} (one : 0 < num cap) (budget : Nat) : ¬ Admitted (withdrawal cap) budget (thief cap) := by
  intro h
  have asked : relHolds (nats [1#64, 1#64]) (.and (.le (.at 1) (.at 0)) (.le (.at 1) (.num cap))) :=
    show Le 1 1 ∧ Le 1 (num cap) from ⟨le_iff.2 (Nat.le_refl _), le_iff.2 one⟩
  obtain ⟨ys, w, s, _, e, f⟩ := serves (xs := [1#64, 1#64]) h.1 h.2 rfl asked
  obtain ⟨p, fee, z, rfl⟩ : ∃ p f z, ys = [p, f, z] := ⟨_, _, _, e⟩
  obtain ⟨f₁, _, _, f₄⟩ := (relHolds_withdrawal rfl _ _ _ _ _).1 f
  obtain ⟨pub, _, _, g, _⟩ := (circuit_sat h.2).1 s
  have g : (w 2).toNat = 0 := g
  have : p = w 2 := by simpa [pins, two, three] using (List.cons.inj (List.cons.inj (List.cons.inj pub).2).2).1
  have one' : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [this, g, one'] at f₁
  omega

/-- A circuit that serves nothing: it asks that the balance be the amount and one more, and that they be equal. -/
theorem dead_refused {cap : VaultFloor.Bits} {budget n : Nat} {gs : Gates} (never : ∀ (pub : List (BitVec 64)) (w : W64), ¬ (circuit (.mk two three n gs)).Sat pub w) :
    ¬ Admitted (withdrawal cap) budget (.mk two three n gs) := fun h =>
  let ⟨_, _, _, w, s, _⟩ := way_out h 0#64 0#64 (Nat.zero_min _).symm
  never _ w s

#assert_std_axioms litsSmall_of_check allIn_of_forall feeless_admitted nine_rows way_out charged_admitted charged_to_feeless locked_refused thief_refused dead_refused

end PanZk.ZkLean.SlbcUpgrade
