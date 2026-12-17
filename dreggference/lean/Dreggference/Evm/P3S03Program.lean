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

`Layout` is the one fact about the graph these proofs take as a hypothesis:
the copies fit before the statement gates. `P3S03Graph.fits` evaluates it on
every build and the Rust parser accepts exactly 384 copies, but no proof
term establishes it. `words_length` proves the matching fact for the rows.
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

/-- The copies end before the statement gates. The kernel runs out of memory
deciding this, so it stays a hypothesis: `P3S03Graph.fits` evaluates it in
compiled code on every build of that file (the count is 384), and the Rust
parser reads exactly 384 copies from the pinned bytes. -/
def Layout : Prop := copies.length ≤ publicAt - copyAt

theorem ports : portCount = 48 := by
  unfold portCount
  rw [layout_sizes.1, layout_sizes.2.1]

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
theorem rowAt_mem {pub : List (BitVec 64)} (hp : pub.length = 44) (lay : Layout)
    {g : Nat × SlabAndRow} (hg : g ∈ gates pub) : rowAt pub g.1 = g.2 ∧ g.1 < gateCount := by
  have hports := ports
  obtain ⟨hs, hc, hq, hn⟩ := sizes
  have l1 : words.length ≤ copyAt - P3S03Graph.start := by rw [words_length, hc, hs]; decide
  have l2 : copies.length ≤ publicAt - copyAt := lay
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
    {pub : List (BitVec 64)} (hp : pub.length = 44) (lay : Layout) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w)
    (h : ∀ i, i < 2 ^ 22 → defect (system basis pub).program z i = zero) : Sat pub w := by
  refine ⟨hp, fun g hg => ?_⟩
  obtain ⟨e, lt⟩ := rowAt_mem hp lay hg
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

Hypotheses and who owes them: `lay` is evaluated by `P3S03Graph.fits`.
`hz`, that the committed table is a table of bits, is a property of the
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
closed form (`P3MaskClosed.maskMatrix_closed`). That the EVM and Rust
evaluators compute the round gates' and the masks' closed forms, and the rest
of the verifier, are not proved. -/
theorem sound (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (lay : Layout) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ Sat pub w) :
    ((tuples S 69).filter (authenticated (system basis pub).program A O)).length * S.length ≤
      137 * S.length ^ 69 + ((tuples S 69).filter (falseOpening z O)).length * S.length :=
  native_or_pcs two hS (laws two basis pub z) A O (Classical.byContradiction fun none =>
    bad (sat_of_defect two basis hp lay w z hz fun i hi =>
      Classical.byContradiction fun ne => none ⟨i, hi, ne⟩))

/-- The same bound when the table carries no valid JoinSplit for the
statement with its inputs at glue words 48 and 400. A valid JoinSplit
includes, for each input, that a dummy has value zero and an index word of
at least `2 ^ 63` (`ValidEvmJsInput.hdummyZero`, `hdummyIdx`), so a table
whose dummy input carried a tree slot's index is among those the bound
covers. -/
theorem sound_joinsplit (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup)
    (basis : Nat → R) (lay : Layout)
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
  sound two hS basis (by simp [mkEvmJsPubIo, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]) lay w z
    hz A O fun sat => bad (valid poolScope poolRoot nf0 nf1 cmOut0 cmOut1 cmOut2 pubAsset pubOut
      recipient memoHash h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 w sat)

end Dreggference.Evm.P3S03Program

#print axioms Dreggference.Evm.P3S03Program.laws
#print axioms Dreggference.Evm.P3S03Program.sound_joinsplit
