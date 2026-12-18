-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Linear
import Dreggference.Evm.P3S03Graph

/-!
# The S03 gates as a `Program`, with both laws

`NativePaymentSound` bounds a prover against an abstract `Program` under
`Laws`. This file supplies the program for the S03 graph.

* `rowAt pub g` is gate `g` of `P3S03Graph.gates pub`, found by its index.
* `system basis pub` reads each of the 2^22 gate bits as three affine forms in
  the bits of the table, and the 71 mask fields from table words `maskAt`
  onward, each as a `basis`-weighted sum of 192 bits. `basis` is the
  GF(2)-basis of the challenge field that `Poly192::new` uses. No theorem here
  depends on which elements it holds.
* `laws` proves `Laws` for it at every table, for every 44-word statement.
* `sat_of_defect` says that a bit table on which every gate bit vanishes is a
  table of words that satisfies `P3S03Graph.Sat`, so `P3S03Graph.valid`
  applies to it.
* `sound` puts these together with `native_or_pcs`.

No fact about the concrete graph is assumed. `layout` proves from the
structure of the checkpoints that the copies fit before the statement gates
(at most 384 of the 512 rows: only the eight capacity lanes of each port's
first state can be copies), and `words_length` the matching fact for the
rows. `P3S03Graph.fits` still checks the emitted graph on every build for the
Rust reader's sake.
-/
namespace Dreggference.Evm.P3S03Program
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak Dsig.Compiler.SlabGadgets
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5JoinSplitEvm.Ports
open PanZk.Keccak.Keccak256Slab
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear Dreggference.Evm.P3S03Graph

/-! ## Bits of a shifted word -/

/-- The bit of `x` that bit `b` of `op.eval x` copies, if any. -/
def opBit : SlabShiftOp → Nat → Option Nat
  | .id, b => some b
  | .sll s, b => if s.toNat ≤ b then some (b - s.toNat) else none
  | .srl s, b => if s.toNat + b < 64 then some (s.toNat + b) else none
  | .sar s, b => some (if min s.toNat 63 + b < 64 then min s.toNat 63 + b else 63)
  | .rotr64 s, b => some ((b + s.toNat % 64 % 64) % 64)
  | .rotr32 s, b => some (if b < 32 then (b + s.toNat % 32) % 32 else 32 + (b - 32 + s.toNat % 32) % 32)
  | .sll32 s, b =>
    if s.toNat < 32 ∧ s.toNat ≤ b % 32 then some (b - s.toNat) else none
  | .srl32 s, b =>
    if s.toNat + b % 32 < 32 then some (s.toNat + b) else none
  | .sll16 s, b =>
    if s.toNat < 16 ∧ s.toNat ≤ b % 16 then some (b - s.toNat) else none

theorem opBit_lt (op : SlabShiftOp) (b : Nat) (hb : b < 64) (s : Nat) (h : opBit op b = some s) :
    s < 64 := by
  cases op <;> simp only [opBit] at h
  · cases h; exact hb
  all_goals first
    | (split at h <;> first | (cases h; omega) | cases h)
    | (cases h; split <;> omega)
    | (cases h; omega)

theorem opBit_eval (op : SlabShiftOp) (x : BitVec 64) (b : Nat) (hb : b < 64) :
    (op.eval x).getLsbD b = (opBit op b).elim false x.getLsbD := by
  cases op with
  | id => rfl
  | sll s =>
    simp only [SlabShiftOp.eval, opBit]
    by_cases big : s.toNat ≥ 64
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat ≤ b by omega)]
      simp
    · rw [ite_eq_right big, BitVec.getLsbD_shiftLeft]
      by_cases le : s.toNat ≤ b
      · rw [ite_eq_left le]
        simp [hb, show ¬ b < s.toNat by omega]
      · rw [ite_eq_right le]
        simp [show b < s.toNat by omega]
  | srl s =>
    simp only [SlabShiftOp.eval, opBit]
    by_cases big : s.toNat ≥ 64
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat + b < 64 by omega)]
      simp
    · rw [ite_eq_right big, BitVec.getLsbD_ushiftRight]
      by_cases lt : s.toNat + b < 64
      · rw [ite_eq_left lt]
        rfl
      · rw [ite_eq_right lt]
        exact BitVec.getLsbD_of_ge _ _ (by omega)
  | sar s =>
    simp only [SlabShiftOp.eval, opBit, Option.elim]
    rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
    simp only [show ¬ 64 ≤ b by omega, decide_false, Bool.not_false, Bool.true_and]
    split <;> rfl
  | rotr64 s =>
    simp only [opBit, Option.elim]
    rw [eval_rotr64, rotr_bit _ _ _ hb]
  | rotr32 s =>
    simp only [SlabShiftOp.eval, opBit, Option.elim]
    rw [BitVec.append_eq, BitVec.getLsbD_append]
    by_cases lo : b < 32
    · simp only [lo, ite_true, BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb']
      have m : s.toNat % 32 % 32 = s.toNat % 32 := Nat.mod_mod _ _
      rw [m]
      split
      · simp only [show s.toNat % 32 + b < 32 by omega, decide_true, Bool.true_and, Nat.zero_add]
        congr 1
        omega
      · simp only [show b - (32 - s.toNat % 32) < 32 by omega, decide_true, Bool.true_and,
          Nat.zero_add]
        congr 1
        omega
    · simp only [lo, ite_false, BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb']
      have m : s.toNat % 32 % 32 = s.toNat % 32 := Nat.mod_mod _ _
      rw [m]
      split
      · simp only [show s.toNat % 32 + (b - 32) < 32 by omega, decide_true, Bool.true_and]
        congr 1
        omega
      · simp only [show b - 32 < 32 by omega, show b - 32 - (32 - s.toNat % 32) < 32 by omega,
          decide_true, Bool.true_and]
        congr 1
        omega
  | sll32 s =>
    simp only [SlabShiftOp.eval, opBit]
    by_cases big : s.toNat ≥ 32
    · rw [ite_eq_left big, ite_eq_right (show ¬ (s.toNat < 32 ∧ s.toNat ≤ b % 32) by omega)]
      simp
    · rw [ite_eq_right big, BitVec.append_eq, BitVec.getLsbD_append]
      by_cases lo : b < 32
      · simp only [lo, ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
        by_cases le : s.toNat ≤ b % 32
        · rw [ite_eq_left ⟨by omega, le⟩]
          simp [show ¬ b < s.toNat by omega, show b - s.toNat < 32 by omega]
        · rw [ite_eq_right (fun h => le h.2)]
          simp [show b < s.toNat by omega]
      · simp only [lo, ite_false, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
        by_cases le : s.toNat ≤ b % 32
        · rw [ite_eq_left ⟨by omega, le⟩]
          simp only [show b - 32 < 32 by omega, show ¬ b - 32 < s.toNat by omega,
            show b - 32 - s.toNat < 32 by omega, decide_true, decide_false, Bool.not_false,
            Bool.true_and, Option.elim]
          congr 1
          omega
        · rw [ite_eq_right (fun h => le h.2)]
          simp [show b - 32 < s.toNat by omega]
  | srl32 s =>
    simp only [SlabShiftOp.eval, opBit]
    by_cases big : s.toNat ≥ 32
    · rw [ite_eq_left big, ite_eq_right (show ¬ s.toNat + b % 32 < 32 by omega)]
      simp
    · rw [ite_eq_right big, BitVec.append_eq, BitVec.getLsbD_append]
      by_cases lo : b < 32
      · simp only [lo, ite_true, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
        by_cases lt : s.toNat + b % 32 < 32
        · rw [ite_eq_left lt]
          simp [show s.toNat + b < 32 by omega]
        · rw [ite_eq_right lt]
          simp [show ¬ s.toNat + b < 32 by omega]
      · simp only [lo, ite_false, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
        by_cases lt : s.toNat + b % 32 < 32
        · rw [ite_eq_left lt]
          simp only [show s.toNat + (b - 32) < 32 by omega, decide_true, Bool.true_and,
            Option.elim]
          congr 1
          omega
        · rw [ite_eq_right lt]
          simp [show ¬ s.toNat + (b - 32) < 32 by omega]
  | sll16 s =>
    by_cases small : s.toNat < 16
    · rw [SlabShiftOp.sll16_getLsbD s small x b hb]
      simp only [opBit]
      by_cases le : s.toNat ≤ b % 16
      · simp [le, small]
      · simp [le]
    · simp only [SlabShiftOp.eval, opBit, show s.toNat ≥ 16 by omega, ↓reduceIte,
        show ¬ (s.toNat < 16 ∧ s.toNat ≤ b % 16) by omega]
      simp

/-! ## Bit forms of a row -/

variable {R : Type} [LawfulIntegralDomain R]

/-- A table of words as a table of bits, bit zero first. -/
def bits (w : Nat → BitVec 64) (i : Nat) : R := bitVal ((w (i / 64)).getLsbD (i % 64))

def termBit (b : Nat) (x : Nat × SlabShiftOp) (t : Nat → R) : R :=
  (opBit x.2 b).elim zero fun s => t (64 * x.1 + s)

/-- Bit `b` of a linear form without its constant, on a table of bits. -/
def linBit (l : SlabLin) (b : Nat) (t : Nat → R) : R := (l.terms.map (termBit b · t)).foldr add zero

def constBit (l : SlabLin) (b : Nat) : R := bitVal (l.constWord.getLsbD b)

/-- Every word a row reads is one of the 2^16 table words. -/
def SideFits (l : SlabLin) : Prop := ∀ x ∈ l.terms, x.1 < 65536
def RowFits (r : SlabAndRow) : Prop := SideFits r.a ∧ SideFits r.b ∧ SideFits r.c

theorem linBit_linear {l : SlabLin} (h : SideFits l) (b : Nat) (hb : b < 64) :
    Linear (2 ^ 22) (linBit (R := R) l b) := by
  refine Linear.total l.terms fun x hx => ?_
  unfold termBit
  cases e : opBit x.2 b with
  | none => exact Linear.null
  | some s =>
    have := opBit_lt x.2 b hb s e
    have := h x hx
    exact Linear.coord (by omega)

private theorem bitVal_xor (two : ∀ x : R, add x x = zero) (x y : Bool) :
    (bitVal (x ^^ y) : R) = add (bitVal x) (bitVal y) := by
  cases x <;> cases y <;> simp [bitVal, add_zero, zero_add, two]

theorem termBit_bits (w : Nat → BitVec 64) (b : Nat) (hb : b < 64) (x : Nat × SlabShiftOp) :
    termBit b x (bits (R := R) w) = bitVal ((x.2.eval (w x.1)).getLsbD b) := by
  rw [opBit_eval _ _ _ hb]
  unfold termBit
  cases e : opBit x.2 b with
  | none => rfl
  | some s =>
    have := opBit_lt x.2 b hb s e
    show bitVal ((w ((64 * x.1 + s) / 64)).getLsbD ((64 * x.1 + s) % 64)) = _
    rw [show (64 * x.1 + s) / 64 = x.1 by omega, show (64 * x.1 + s) % 64 = s by omega]
    rfl

/-- On a table of bits the two parts of a form add up to the bit of its value. -/
theorem lin_bits (two : ∀ x : R, add x x = zero) (l : SlabLin) (w : Nat → BitVec 64) (b : Nat)
    (hb : b < 64) :
    add (constBit l b) (linBit l b (bits w)) = (bitVal ((l.eval w).getLsbD b) : R) := by
  have terms : ∀ ts : List (Nat × SlabShiftOp),
      ((ts.map (termBit b · (bits (R := R) w))).foldr add zero) =
        bitVal ((termsXor w ts).getLsbD b) := by
    intro ts
    induction ts with
    | nil => simp [termsXor_nil, bitVal]
    | cons x xs ih =>
      rw [List.map_cons, List.foldr_cons, ih, termBit_bits w b hb, ← bitVal_xor two,
        show x :: xs = (x.1, x.2) :: xs from rfl, termsXor_cons, BitVec.getLsbD_xor]
  rw [eval_eq, BitVec.getLsbD_xor, bitVal_xor two]
  unfold linBit constBit
  rw [terms]

/-! ## Gates by index -/

def zeroRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

/-- Gate `g` of the S03 graph for a statement. -/
def rowAt (pub : List (BitVec 64)) (g : Nat) : SlabAndRow :=
  if g < start then
    if firstRound (g / 1024) ≤ g % 1024 / 32 ∧ g % 1024 / 32 < 24 ∧ g % 32 < 25 then
      roundRow (cell (g / 1024) (g % 1024 / 32) 0) (rcF (g % 1024 / 32)) (g % 32)
    else zeroRow
  else if g < copyAt then words.getD (g - start) zeroRow
  else if g < publicAt then
    match copies[g - copyAt]? with
    | some c => sameRow c.1 c.2
    | none => zeroRow
  else if g < publicAt + 44 then fixRow (start + (g - publicAt)) (pub.getD (g - publicAt) 0#64)
  else if g = publicAt + 44 then zeroGate.2
  else zeroRow

set_option maxRecDepth 100000 in
/-- The 2,195 relocated rows end before the copies. -/
theorem words_length : words.length = 2195 := by decide +kernel

theorem ports : portCount = 48 := by
  unfold portCount
  rw [layout_sizes.1, layout_sizes.2.1]

/-! ## The copies fit before the statement gates

A checkpoint lane is a copy when its word lives elsewhere. `address` puts a
word above the zero word at the first lane that carries it, so a lane is not a
copy when no earlier lane carries its word. The words of all lanes but the
eight capacity lanes of each port's first state are distinct (`lane_index`),
and a capacity lane carries the zero word or a capacity output of the port
before (`lane_index_capacity`). So only those 8 · 48 = 384 lanes can be
copies, and they fit in the 512 rows from `copyAt`. -/

private theorem kc : kCount = 42 := layout_sizes.1

/-- The physical word of logical word `kBase s + j` of a Keccak-256 port. -/
private theorem physical_k {s j : Nat} (hs : s < 42) (hj : j < 625) :
    physical (kBase s + j) =
      if j < 17 then kStart s + j
      else if j < 25 then (if kSecond s then kStart (s - 1) + 42 + j else zeroWord)
      else if 300 ≤ j ∧ j < 325 then kStart s + 17 + (j - 300)
      else if 600 ≤ j then kStart s + 42 + (j - 600)
      else wordCount := by
  have e1 : ¬ kBase s + j < kBase 0 := by unfold kBase; omega
  have e2 : kBase s + j < tBase 0 := by unfold tBase kBase; rw [kc]; omega
  have e3 : (kBase s + j - kBase 0) / 625 = s := by unfold kBase; omega
  have e4 : (kBase s + j - kBase 0) % 625 = j := by unfold kBase; omega
  unfold physical
  rw [ite_eq_right e1, ite_eq_left e2]
  simp only [e3, e4, Bool.and_eq_true, decide_eq_true_eq]

/-- The physical word of logical word `tBase s + j` of a TurboSHAKE port. -/
private theorem physical_t {s j : Nat} (hs : s < 6) (hj : j < 325) :
    physical (tBase s + j) =
      if j < 17 then tStart s + j
      else if j < 25 then zeroWord
      else if 300 ≤ j then tStart s + 17 + (j - 300)
      else wordCount := by
  have e1 : ¬ tBase s + j < kBase 0 := by unfold tBase kBase; omega
  have e2 : ¬ tBase s + j < tBase 0 := by unfold tBase; omega
  have e3 : (tBase s + j - tBase 0) / 325 = s := by unfold tBase; omega
  have e4 : (tBase s + j - tBase 0) % 325 = j := by unfold tBase; omega
  unfold physical
  rw [ite_eq_right e1, ite_eq_right e2]
  simp only [e3, e4]

/-- The word index of every checkpoint lane outside the eight capacity lanes
of a port's first state, in closed form. -/
theorem lane_index {p off j : Nat} (hp : p < 48) (ho : off ∈ quarterOffsets p) (hj : j < 25)
    (hn : ¬ (off = 0 ∧ 17 ≤ j)) :
    (p < 42 ∧ off = 0 ∧ quarterIndex p off j = 860 + 67 * p + j) ∨
    (p < 42 ∧ off = 150 ∧ quarterIndex p off j = 3926 + 50 * p + j) ∨
    (p < 42 ∧ off = 300 ∧ quarterIndex p off j = 877 + 67 * p + j) ∨
    (p < 42 ∧ off = 450 ∧ quarterIndex p off j = 3951 + 50 * p + j) ∨
    (p < 42 ∧ off = 600 ∧ quarterIndex p off j = 902 + 67 * p + j) ∨
    (42 ≤ p ∧ off = 0 ∧ quarterIndex p off j = 3674 + 42 * (p - 42) + j) ∨
    (42 ≤ p ∧ off = 150 ∧ quarterIndex p off j = 6026 + 25 * (p - 42) + j) ∨
    (42 ≤ p ∧ off = 300 ∧ quarterIndex p off j = 3691 + 42 * (p - 42) + j) := by
  have wc : wordCount = 3926 := layout_sizes.2.2
  have q : ∀ o, o ≠ 150 → o ≠ 450 → quarterIndex p o j =
      physical ((if p < 42 then kBase p else tBase (p - 42)) + o + j) := by
    intro o h1 h2
    unfold quarterIndex portIndex
    rw [kc, ite_eq_right h1, ite_eq_right h2]
  have q150 : quarterIndex p 150 j =
      if p < 42 then wordCount + 50 * p + j else wordCount + 50 * 42 + 25 * (p - 42) + j := by
    unfold quarterIndex
    rw [kc, ite_eq_left rfl]
  have q450 : quarterIndex p 450 j = wordCount + 50 * p + 25 + j := by
    unfold quarterIndex
    rw [ite_eq_right (by decide), ite_eq_left rfl]
  unfold quarterOffsets at ho
  rw [kc] at ho
  by_cases k : p < 42
  · rw [ite_eq_left k] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · have h : quarterIndex p 0 j = 860 + 67 * p + j := by
        rw [q 0 (by decide) (by decide), ite_eq_left k, Nat.add_zero, physical_k k (by omega),
          ite_eq_left (by omega)]
        unfold kStart zeroWord; omega
      omega
    · rw [q150, ite_eq_left k]; omega
    · have h : quarterIndex p 300 j = 877 + 67 * p + j := by
        rw [q 300 (by decide) (by decide), ite_eq_left k, Nat.add_assoc, physical_k k (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        unfold kStart zeroWord; omega
      omega
    · rw [q450]; omega
    · have h : quarterIndex p 600 j = 902 + 67 * p + j := by
        rw [q 600 (by decide) (by decide), ite_eq_left k, Nat.add_assoc, physical_k k (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        unfold kStart zeroWord; omega
      omega
  · rw [ite_eq_right k] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · have h : quarterIndex p 0 j = 3674 + 42 * (p - 42) + j := by
        rw [q 0 (by decide) (by decide), ite_eq_right k, Nat.add_zero, physical_t (by omega) (by omega),
          ite_eq_left (by omega)]
        have := kc; unfold tStart kStart zeroWord; omega
      omega
    · rw [q150, ite_eq_right k]; omega
    · have h : quarterIndex p 300 j = 3691 + 42 * (p - 42) + j := by
        rw [q 300 (by decide) (by decide), ite_eq_right k, Nat.add_assoc, physical_t (by omega) (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have := kc; unfold tStart kStart zeroWord; omega
      omega

/-- The eight capacity lanes of a port's first state read the zero word or,
for a second block, the capacity output of the port before. -/
theorem lane_index_capacity {p j : Nat} (hp : p < 48) (hj : j < 25) (h17 : 17 ≤ j) :
    quarterIndex p 0 j = zeroWord ∨
    (1 ≤ p ∧ p < 42 ∧ quarterIndex p 0 j = 902 + 67 * (p - 1) + j) := by
  have q : quarterIndex p 0 j = physical ((if p < 42 then kBase p else tBase (p - 42)) + j) := by
    unfold quarterIndex portIndex
    rw [kc, ite_eq_right (by decide), ite_eq_right (by decide), Nat.add_zero]
  by_cases k : p < 42
  · have h : quarterIndex p 0 j = if kSecond p then kStart (p - 1) + 42 + j else zeroWord := by
      rw [q, ite_eq_left k, physical_k k (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    cases e : kSecond p
    · rw [e] at h
      exact Or.inl h
    · rw [e, ite_eq_left rfl] at h
      have : p ≠ 0 := by rintro rfl; exact absurd e (by decide)
      have hz : zeroWord = 859 := rfl
      unfold kStart at h
      omega
  · have h : quarterIndex p 0 j = zeroWord := by
      rw [q, ite_eq_right k, physical_t (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    exact Or.inl h

/-- The checkpoint lanes of port `p`. -/
private def portLanes (p : Nat) : List (Nat × Nat) :=
  (quarterOffsets p).flatMap fun off =>
    (List.range 25).map fun j => (quarterIndex p off j, cell p (firstRound p + off / 25) j)

private theorem checkpoints_eq : checkpoints = (List.range 48).flatMap portLanes := by
  unfold checkpoints portLanes
  rw [ports]

/-- **A checkpoint lane outside the eight capacity lanes of a port's first
state lives at its own word's address**: no earlier lane carries its word,
because the other lanes' words are distinct (`lane_index`) and a capacity lane
carries the zero word or a word of an earlier port (`lane_index_capacity`). -/
theorem address_lane {p off j : Nat} (hp : p < 48) (ho : off ∈ quarterOffsets p) (hj : j < 25)
    (hn : ¬ (off = 0 ∧ 17 ≤ j)) :
    address (quarterIndex p off j) = cell p (firstRound p + off / 25) j := by
  have hi := lane_index hp ho hj hn
  have hz : zeroWord = 859 := rfl
  unfold address
  rw [ite_eq_right (by omega), checkpoints_eq, show 48 = (p + 1) + (47 - p) by omega, List.range_add,
    List.flatMap_append, List.find?_append]
  have mem : (quarterIndex p off j, cell p (firstRound p + off / 25) j) ∈
      (List.range (p + 1)).flatMap portLanes :=
    List.mem_flatMap.2 ⟨p, List.mem_range.2 (by omega),
      List.mem_flatMap.2 ⟨off, ho, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩
  cases hx : ((List.range (p + 1)).flatMap portLanes).find? (·.1 == quarterIndex p off j) with
  | none => exact absurd (List.find?_eq_none.1 hx _ mem) (by simp)
  | some x =>
    rw [Option.some_or]
    have he := List.find?_some hx
    obtain ⟨a, ha, hx'⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hx)
    obtain ⟨off', ho', hx'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hx'
    have ha := List.mem_range.1 ha
    have hj' := List.mem_range.1 hj'
    have he : quarterIndex a off' j' = quarterIndex p off j := by simpa using he
    by_cases hn' : off' = 0 ∧ 17 ≤ j'
    · obtain ⟨rfl, h17⟩ := hn'
      have hc := lane_index_capacity (p := a) (by omega) hj' h17
      omega
    · have hi' := lane_index (p := a) (by omega) ho' hj' hn'
      obtain ⟨rfl, rfl, rfl⟩ : a = p ∧ off' = off ∧ j' = j := by omega
      rfl

private theorem filter_flatMap_le {α β : Type} (P : β → Bool) (G : α → List β) (k : Nat) :
    ∀ l : List α, (∀ a ∈ l, ((G a).filter P).length ≤ k) → ((l.flatMap G).filter P).length ≤ k * l.length
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons, Nat.mul_succ]
    have := filter_flatMap_le P G k l fun b hb => h b (List.mem_cons_of_mem a hb)
    have := h a List.mem_cons_self
    omega

/-- Only the eight capacity lanes of a port's first state can be copies. -/
private theorem port_copies {p : Nat} (hp : p < 48) :
    ((portLanes p).filter fun c => address c.1 != c.2).length ≤ 8 := by
  have own : ∀ off j, off ∈ quarterOffsets p → j < 25 → ¬ (off = 0 ∧ 17 ≤ j) →
      (address (quarterIndex p off j) != cell p (firstRound p + off / 25) j) = false := by
    intro off j ho hj hn
    rw [address_lane hp ho hj hn]
    exact bne_self_eq_false _
  have offs : quarterOffsets p = 0 :: (if p < kCount then [150, 300, 450, 600] else [150, 300]) := by
    unfold quarterOffsets
    split <;> rfl
  unfold portLanes
  have r0 : ((List.range 17).map fun j => (quarterIndex p 0 j, cell p (firstRound p + 0 / 25) j)).filter
      (fun c => address c.1 != c.2) = [] := by
    refine List.filter_eq_nil_iff.2 fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have hj := List.mem_range.1 hj
    rw [own 0 j (by rw [offs]; exact List.mem_cons_self) (by omega) (by omega)]
    decide
  have rest : (((if p < kCount then [150, 300, 450, 600] else [150, 300]).flatMap fun off =>
      (List.range 25).map fun j => (quarterIndex p off j, cell p (firstRound p + off / 25) j)).filter
      (fun c => address c.1 != c.2)) = [] := by
    refine List.filter_eq_nil_iff.2 fun c hc => ?_
    obtain ⟨off, ho, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have hj := List.mem_range.1 hj
    have h0 : off ≠ 0 := by
      split at ho <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ho <;> omega
    rw [own off j (by rw [offs]; exact List.mem_cons_of_mem _ ho) (by omega) (by omega)]
    decide
  have r25 : List.range 25 = List.range 17 ++ (List.range 8).map (17 + ·) :=
    List.range_add (n := 17) (m := 8)
  rw [offs, List.flatMap_cons, List.filter_append, List.length_append, rest, r25, List.map_append,
    List.filter_append, List.length_append, r0]
  have := List.length_filter_le (fun c : Nat × Nat => address c.1 != c.2)
    ((List.map (fun x => 17 + x) (List.range 8)).map fun j =>
      (quarterIndex p 0 j, cell p (firstRound p + 0 / 25) j))
  simp only [List.length_map, List.length_range] at this
  simp only [List.length_nil]
  omega

/-- **The 384 checkpoint copies fit in the 512 rows before the statement
gates**, for the concrete graph, by its structure. -/
theorem layout : copies.length ≤ publicAt - copyAt := by
  unfold copies
  rw [List.length_map, checkpoints_eq]
  have := filter_flatMap_le (fun c => address c.1 != c.2) portLanes 8 (List.range 48)
    fun a ha => port_copies (List.mem_range.1 ha)
  rw [List.length_range] at this
  exact Nat.le_trans this (by decide)

private theorem sizes : P3S03Graph.start = 49152 ∧ copyAt = 53248 ∧ publicAt = 53760 ∧
    gateCount = 65536 := ⟨rfl, rfl, rfl, rfl⟩

theorem rowAt_round (pub : List (BitVec 64)) {p t j : Nat} (hp : p < 48)
    (t0 : firstRound p ≤ t) (t1 : t < 24) (hj : j < 25) :
    rowAt pub (cell p t j) = roundRow (cell p t 0) (rcF t) j := by
  obtain ⟨hs, -, -, -⟩ := sizes
  have e1 : cell p t j / 1024 = p := by unfold cell; omega
  have e2 : cell p t j % 1024 / 32 = t := by unfold cell; omega
  have e3 : cell p t j % 32 = j := by unfold cell; omega
  have lt : cell p t j < P3S03Graph.start := by unfold cell; omega
  rw [rowAt, ite_eq_left lt, e1, e2, e3, ite_eq_left ⟨t0, t1, hj⟩]

theorem rowAt_word (pub : List (BitVec 64)) {i : Nat} (hi : P3S03Graph.start + i < copyAt) :
    rowAt pub (P3S03Graph.start + i) = words.getD i zeroRow := by
  rw [rowAt, ite_eq_right (by omega), ite_eq_left hi, Nat.add_sub_cancel_left]

theorem rowAt_copy (pub : List (BitVec 64)) {i : Nat} (hi : copyAt + i < publicAt) :
    rowAt pub (copyAt + i) = match copies[i]? with
      | some c => sameRow c.1 c.2
      | none => zeroRow := by
  obtain ⟨hs, hc, -, -⟩ := sizes
  rw [rowAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi,
    Nat.add_sub_cancel_left]

theorem rowAt_public (pub : List (BitVec 64)) {i : Nat} (hi : i < 44) :
    rowAt pub (publicAt + i) = fixRow (P3S03Graph.start + i) (pub.getD i 0#64) := by
  obtain ⟨hs, hc, hq, -⟩ := sizes
  rw [rowAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem rowAt_zero (pub : List (BitVec 64)) : rowAt pub (publicAt + 44) = zeroGate.2 := by
  obtain ⟨hs, hc, hq, -⟩ := sizes
  rw [rowAt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

/-- Every listed gate is the gate at its index, and its index is a gate. -/
theorem rowAt_mem {pub : List (BitVec 64)} (hp : pub.length = 44)
    {g : Nat × SlabAndRow} (hg : g ∈ gates pub) : rowAt pub g.1 = g.2 ∧ g.1 < gateCount := by
  have hports := ports
  obtain ⟨hs, hc, hq, hn⟩ := sizes
  have l1 : words.length ≤ copyAt - P3S03Graph.start := by rw [words_length, hc, hs]; decide
  have l2 : copies.length ≤ publicAt - copyAt := layout
  unfold gates at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · obtain ⟨p, hp', hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨t, ht, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hp' := List.mem_range.1 hp'
    have hj := List.mem_range.1 hj
    obtain ⟨t0, t1⟩ := List.mem_range'_1.1 ht
    have f : firstRound p ≤ 12 := by unfold firstRound; split <;> omega
    have lt : cell p t j < gateCount := by unfold cell; omega
    exact ⟨rowAt_round pub (by omega) t0 (by omega) hj, lt⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    obtain ⟨r, i⟩ := r
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 hr
    have il : i < words.length := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨?_, show P3S03Graph.start + i < gateCount by omega⟩
    show rowAt pub (P3S03Graph.start + i) = r
    rw [rowAt_word pub (by omega), List.getD_eq_getElem?_getD, hi]
    rfl
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hg
    obtain ⟨c, i⟩ := c
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 hc'
    have il : i < copies.length := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨?_, show copyAt + i < gateCount by omega⟩
    show rowAt pub (copyAt + i) = sameRow c.1 c.2
    rw [rowAt_copy pub (by omega), hi]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    obtain ⟨v, i⟩ := v
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 hv
    have il : i < pub.length := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨?_, show publicAt + i < gateCount by omega⟩
    show rowAt pub (publicAt + i) = fixRow (P3S03Graph.start + i) v
    rw [rowAt_public pub (by omega), List.getD_eq_getElem?_getD, hi]
    rfl
  · subst hg
    exact ⟨rowAt_zero pub, show publicAt + 44 < gateCount by omega⟩

/-! ## Every gate reads table words -/

theorem bLin_lt (b i : Nat) : ∀ x ∈ (bLin b i).terms, x.1 < b + 25 := by
  intro x hx
  have hl := piSrc_lt i
  simp only [bLin, thetaLin, colLin, SlabLin.xor, SlabLin.shift, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (show _ < b + 25; omega)

theorem roundRow_fits {b i : Nat} (hb : b + 57 ≤ 65536) (hi : i < 25) (rc : BitVec 64) :
    RowFits (roundRow b rc i) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := bLin_lt b _ x hx
    omega
  · have := bLin_lt b _ x hx
    omega
  · have hx' : x ∈ (bLin b i).terms ++ [(b + 32 + i, SlabShiftOp.id)] := by
      simpa [roundRow, SlabLin.xor, SlabLin.word, SlabLin.const] using hx
    rcases List.mem_append.1 hx' with h | h
    · have := bLin_lt b _ x h
      omega
    · rw [List.mem_singleton.1 h]
      show b + 32 + i < 65536
      omega

theorem checkpoint_lt {c : Nat × Nat} (hc : c ∈ checkpoints) : c.2 < 49152 := by
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨off, ho, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  have hp := List.mem_range.1 hp
  have hj := List.mem_range.1 hj
  have hports := ports
  have top : firstRound p + off / 25 ≤ 24 := by
    unfold quarterOffsets at ho
    unfold firstRound
    by_cases hk : p < kCount
    · rw [ite_eq_left hk] at ho ⊢
      simp at ho
      omega
    · rw [ite_eq_right hk] at ho ⊢
      simp at ho
      omega
  show cell p (firstRound p + off / 25) j < 49152
  unfold cell
  omega

theorem address_lt (i : Nat) : address i < 65536 := by
  unfold address
  split
  · rename_i h
    have hz : zeroWord = 859 := rfl
    have hs : P3S03Graph.start = 49152 := rfl
    unfold ordinary
    split <;> omega
  · split
    · rename_i c hc
      have := checkpoint_lt (List.mem_of_find?_eq_some hc)
      omega
    · omega

theorem moveRow_fits (r : SlabAndRow) : RowFits (moveRow r) := by
  have side : ∀ l : SlabLin, SideFits (moveLin l) := by
    intro l x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact address_lt _
  exact ⟨side _, side _, side _⟩

private theorem word_fits {x : Nat} (hx : x < 65536) : SideFits (SlabLin.word x) := by
  intro y hy
  rw [List.mem_singleton.1 hy]
  exact hx

private theorem const_fits (v : BitVec 64) : SideFits (SlabLin.const v) := fun _ h => by cases h

theorem zeroRow_fits : RowFits zeroRow := ⟨const_fits _, const_fits _, const_fits _⟩

theorem rowAt_fits (pub : List (BitVec 64)) (g : Nat) : RowFits (rowAt pub g) := by
  obtain ⟨hs, hc, hq, -⟩ := sizes
  have hz : zeroWord = 859 := rfl
  unfold rowAt
  split
  · split
    · rename_i lt ok
      refine roundRow_fits ?_ ok.2.2 _
      unfold cell
      omega
    · exact zeroRow_fits
  · split
    · rw [List.getD_eq_getElem?_getD]
      cases e : words[g - P3S03Graph.start]? with
      | none => exact zeroRow_fits
      | some r =>
        obtain ⟨r0, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
        exact moveRow_fits r0
    · split
      · split
        · rename_i c e
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
          have := checkpoint_lt (List.mem_filter.1 hc0).1
          exact ⟨const_fits _, word_fits (by show c0.2 < 65536; omega), word_fits (address_lt _)⟩
        · exact zeroRow_fits
      · split
        · exact ⟨const_fits _, word_fits (by omega), const_fits _⟩
        · split
          · exact ⟨const_fits _, word_fits (by show P3S03Graph.start + zeroWord < 65536; omega),
              const_fits _⟩
          · exact zeroRow_fits

/-! ## The program -/

def maskAt := 65024

/-- Mask field `j`: 192 table bits from word `maskAt + 4 j`, weighted by the basis. -/
def maskField (basis : Nat → R) (j : Nat) (t : Nat → R) : R :=
  ((List.range 192).map fun k =>
    mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64))).foldr add zero

theorem maskField_linear (basis : Nat → R) {j : Nat} (hj : j < 71) :
    Linear (2 ^ 22) (maskField basis j) := by
  refine Linear.total (f := fun k t => mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64)))
    (List.range 192) fun k hk => ?_
  have hk := List.mem_range.1 hk
  have hm : maskAt = 65024 := rfl
  have lt : 64 * (maskAt + 4 * j + k / 64) + k % 64 < 2 ^ 22 := by
    rw [hm, show (2 : Nat) ^ 22 = 4194304 from rfl]
    omega
  exact (Linear.coord lt).times (basis k)

/-- Round zero sends five free coefficients and later rounds three. Their
masks are fields 3 to 7, then three per round. -/
def roundMask (basis : Nat → R) (i : Nat) : Mask R :=
  if i = 0 then
    (maskField basis 3, [maskField basis 4, maskField basis 5, maskField basis 6, maskField basis 7])
  else if i < 22 then
    (maskField basis (5 + 3 * i), [maskField basis (6 + 3 * i), maskField basis (7 + 3 * i)])
  else (fun _ => zero, [])

theorem roundMask_linear (basis : Nat → R) (i : Nat) : (roundMask basis i).Linear (2 ^ 22) := by
  have field : ∀ j, j < 71 → Linear (2 ^ 22) (maskField basis j) :=
    fun j hj => maskField_linear basis hj
  unfold roundMask
  by_cases z : i = 0
  · rw [ite_eq_left z]
    refine ⟨field 3 (by decide), fun f hf => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact field 4 (by decide)
    · exact field 5 (by decide)
    · exact field 6 (by decide)
    · exact field 7 (by decide)
  · rw [ite_eq_right z]
    by_cases hi : i < 22
    · rw [ite_eq_left hi]
      refine ⟨field (5 + 3 * i) (by omega), fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact field (6 + 3 * i) (by omega)
      · exact field (7 + 3 * i) (by omega)
    · rw [ite_eq_right hi]
      exact ⟨Linear.null, fun f hf => by cases hf⟩

/-- The S03 gate bits and masks for a statement. Bit `i` belongs to gate
`i / 64`. Fields 0, 1 and 2 mask the three endpoint readings. -/
def system (basis : Nat → R) (pub : List (BitVec 64)) : Affine R where
  ca i := constBit (rowAt pub (i / 64)).a (i % 64)
  cb i := constBit (rowAt pub (i / 64)).b (i % 64)
  cc i := constBit (rowAt pub (i / 64)).c (i % 64)
  la i := linBit (rowAt pub (i / 64)).a (i % 64)
  lb i := linBit (rowAt pub (i / 64)).b (i % 64)
  lc i := linBit (rowAt pub (i / 64)).c (i % 64)
  mua := maskField basis 0
  mub := maskField basis 1
  muc := maskField basis 2
  masks := roundMask basis

theorem lawful (basis : Nat → R) (pub : List (BitVec 64)) : (system basis pub).Lawful 22 where
  la i := linBit_linear (rowAt_fits pub _).1 _ (Nat.mod_lt _ (by decide))
  lb i := linBit_linear (rowAt_fits pub _).2.1 _ (Nat.mod_lt _ (by decide))
  lc i := linBit_linear (rowAt_fits pub _).2.2 _ (Nat.mod_lt _ (by decide))
  mua := show Linear _ (maskField basis 0) from maskField_linear basis (by decide)
  mub := show Linear _ (maskField basis 1) from maskField_linear basis (by decide)
  muc := show Linear _ (maskField basis 2) from maskField_linear basis (by decide)
  masks := roundMask_linear basis
  degree i hi := by
    show (roundMask basis i).2.length + 1 ≤ gateDeg i
    unfold roundMask gateDeg
    by_cases z : i = 0
    · rw [ite_eq_left z, ite_eq_left z]
      simp
    · rw [ite_eq_right z, ite_eq_left hi, ite_eq_right z]
      simp

/-- **`Laws` for the S03 program**, at every table and for every statement. -/
theorem laws (two : ∀ x : R, add x x = zero) (basis : Nat → R) (pub : List (BitVec 64))
    (z : Nat → R) : Laws (system basis pub).program z :=
  Affine.laws two _ 22 (lawful basis pub) z

/-! ## From gate bits back to the graph -/

private theorem bool_gate (a b c : Bool)
    (h : add (mul (bitVal a) (bitVal b)) (bitVal c) = (zero : R)) : ((a && b) ^^ c) = false := by
  have ne : (one : R) ≠ zero := fun e => LawfulIntegralDomain.zero_ne_one e.symm
  cases a <;> cases b <;> cases c <;>
    first
      | rfl
      | (exfalso; apply ne; simpa [bitVal, mul_zero, zero_mul, mul_one, add_zero, zero_add] using h)

/-- **If every gate bit vanishes on a table of bits, the table of words
satisfies the S03 graph.** `hz` says the committed shares add up to the bits
of `w`. -/
theorem sat_of_defect (two : ∀ x : R, add x x = zero) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w)
    (h : ∀ i, i < 2 ^ 22 → defect (system basis pub).program z i = zero) : Sat pub w := by
  refine ⟨hp, fun g hg => ?_⟩
  obtain ⟨e, lt⟩ := rowAt_mem hp hg
  have hn : gateCount = 65536 := rfl
  show (g.2.a.eval w &&& g.2.b.eval w) ^^^ g.2.c.eval w = 0#64
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have d := h (64 * g.1 + b) (by omega)
  have q : (64 * g.1 + b) / 64 = g.1 := by omega
  have r : (64 * g.1 + b) % 64 = b := by omega
  unfold defect at d
  simp only [Affine.program, system, hz, q, r, e, lin_bits two _ w b hb] at d
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, bool_gate _ _ _ d]
  simp

variable [DecidableEq R]

/-- **Interactive soundness of the S03 prefix for the emitted graph.** Draw
the 69 challenges from a duplicate-free list `S` in a field of characteristic
two. If the committed bit table does not satisfy the S03 gates for the
statement, at most `137 |S|^68` challenge tuples pass every check with an
authenticated opening, plus those on which the opening itself is false.

Hypotheses and who owes them: `hz`, that the committed table is a table of bits, is a property of the
binary commitment. `O` is any opening procedure, and its error is the last
term. That the verifier's final evaluation is the multilinear extension of
`(system basis pub).program.weight` is a statement about the Rust and EVM
evaluators. For the ordinary gates' share it is proved on the EVM:
`P3OrdinaryEvm.s03_frame` states that the compiled ordinary interpreter returns
`ordConst` and `ordMatrix` from its first byte, unless the ordinary tape has an
explicit Keccak-256 collision, and `P3OrdinarySound.close_values` places them
in the constant and the weights' extension. The other shares are in closed
form: `P3S03Rounds.close_closed` states the constant and the weights'
extension as the round gates' closed forms (`roundConst_closed`,
`roundMatrix_closed`), the ordinary tape's two registers and the masks'
closed form (`P3MaskClosed.maskMatrix_closed`). The deployed round evaluator
returns the round gates' closed forms (`P3RegularS03Run.regular_frame`), so the
words the AIR contract combines from the two evaluators are the constant and the
weights' extension minus the masks' closed form
(`P3PaymentClosing.s03_closing`). Not proved: that the AIR contract's mask word
is the masks' closed form (`P3MaskClosed.maskClosed_contract` states the form
it evaluates), the Rust evaluators, and the rest of the verifier. -/
theorem sound (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ Sat pub w) :
    ((tuples S 69).filter (authenticated (system basis pub).program A O)).length * S.length ≤
      137 * S.length ^ 69 + ((tuples S 69).filter (falseOpening z O)).length * S.length :=
  native_or_pcs two hS (laws two basis pub z) A O (Classical.byContradiction fun none =>
    bad (sat_of_defect two basis hp w z hz fun i hi =>
      Classical.byContradiction fun ne => none ⟨i, hi, ne⟩))

/-- The same bound when the table carries no valid JoinSplit for the
statement with its inputs at glue words 48 and 400. A valid JoinSplit
includes, for each input, that a dummy has value zero and an index word of
at least `2 ^ 63` (`ValidEvmJsInput.hdummyZero`, `hdummyIdx`), so a table
whose dummy input carried a tree slot's index is among those the bound
covers. -/
theorem sound_joinsplit (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup)
    (basis : Nat → R)
    (poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut recipient memoHash :
      List (BitVec 64))
    (h1 : poolScope.length = 4) (h2 : poolRoot.length = 4) (h3 : nf0.length = 4)
    (h4 : nf1.length = 4) (h5 : cmOut0.length = 4) (h6 : cmOut1.length = 4)
    (h7 : cmOut2.length = 4) (h8 : pubAsset.length = 4) (h9 : pubOut.length = 4)
    (h10 : recipient.length = 4) (h11 : memoHash.length = 4)
    (w : Nat → BitVec 64) (z : Nat → R) (hz : logical z = bits w) (A : Strategy R)
    (O : Opening R)
    (bad : ¬ ∃ V : ValidPool5JoinSplitEvm depth poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2
      pubAsset pubOut recipient memoHash,
      EvmJsInputAt (w ∘ address) 48 V.in0 ∧ EvmJsInputAt (w ∘ address) 400 V.in1) :
    let pub := mkEvmJsPubIo poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut
      recipient memoHash
    ((tuples S 69).filter (authenticated (system basis pub).program A O)).length * S.length ≤
      137 * S.length ^ 69 + ((tuples S 69).filter (falseOpening z O)).length * S.length :=
  sound two hS basis (by simp [mkEvmJsPubIo, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]) w z
    hz A O fun sat => bad (valid poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut
      recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 w sat)

end Dreggference.Evm.P3S03Program

#print axioms Dreggference.Evm.P3S03Program.laws
#print axioms Dreggference.Evm.P3S03Program.sound_joinsplit

open Dreggference.Evm.P3S03Program in
#assert_std_axioms layout address_lane
