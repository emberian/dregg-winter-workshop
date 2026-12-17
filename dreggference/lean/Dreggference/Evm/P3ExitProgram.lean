-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Program
import Dreggference.Evm.P3ExitGraph

/-!
# The ExitP gates as a `Program`, with both laws

The ExitP counterpart of `P3S03Program`, over a table of 2^14 words.

* `rowAt k g` is gate `g` of `P3ExitGraph.gates k`, found by its index.
* `system basis pub` reads each of the 2^20 gate bits as three affine forms in
  the bits of the table, and the 65 mask fields from table words `maskAt`
  (15872) onward, each a `basis`-weighted sum of 192 bits. Twenty gate
  variables: the gate sumcheck runs twenty rounds, the first with five free
  coefficients and the others with three.
* `laws` proves `Laws (system basis pub).program z 20` at every table.
* `sat_of_defect` says that a bit table on which every gate bit vanishes is a
  table of words satisfying `P3ExitGraph.Sat`.
* `sound` puts these together with `exit_or_pcs`: the bound is
  at most `125 |S|^62` of the `|S|^63` challenge tuples of the twenty-round
  prefix pass for a table that does not satisfy the graph.

`Layout` is the fact about the concrete graph these proofs take as a
hypothesis: the gate indices are distinct and below 2^14, and every gate
reads table words below 2^14. `P3ExitGraph.fits` evaluates it on every build
(distinctness by sorting the 13,924 indices); no proof term establishes it.
`gates_shape` proves that it does not depend on the statement.
-/
namespace Dreggference.Evm.P3ExitProgram
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3Linear
open Dreggference.Evm.P3S03Program (opBit opBit_lt bits termBit linBit constBit lin_bits)
open Dreggference.Evm.P3ExitGraph

/-! ## What a gate reads, apart from the statement -/

/-- Index and the terms of the three sides. -/
def strip (g : Nat × SlabAndRow) : Nat × List (Nat × SlabShiftOp) × List (Nat × SlabShiftOp) ×
    List (Nat × SlabShiftOp) := (g.1, g.2.a.terms, g.2.b.terms, g.2.c.terms)

def stripRow (r : SlabAndRow) : List (Nat × SlabShiftOp) × List (Nat × SlabShiftOp) ×
    List (Nat × SlabShiftOp) := (r.a.terms, r.b.terms, r.c.terms)

theorem limbRow_strip (k k' : Nat → BitVec 64) (x : Nat) (l : SlabLin) (s : Option Nat) :
    stripRow (limbRow k x l s) = stripRow (limbRow k' x l s) := by
  cases s <;> rfl

theorem absorb_strip (k k' : Nat → BitVec 64) (p : Nat) (f : Nat → SlabLin) (s : Nat → Option Nat) :
    (absorb k p f s).map stripRow = (absorb k' p f s).map stripRow := by
  unfold absorb
  simp only [List.map_map]
  exact List.map_congr_left fun j _ => limbRow_strip k k' _ _ _

theorem outRows_strip (k k' : Nat → BitVec 64) :
    (outRows k).map stripRow = (outRows k').map stripRow := by
  unfold outRows
  simp only [List.map_flatMap, List.map_map]
  rfl

theorem ordinary_strip (k k' : Nat → BitVec 64) :
    (ordinary k).map stripRow = (ordinary k').map stripRow := by
  unfold ordinary
  simp only [List.map_append, absorb_strip k k', outRows_strip k k']

theorem zipIdx_strip (l : List SlabAndRow) (n : Nat) :
    (l.zipIdx n).map (fun r => strip (ordinaryAt + r.2, r.1)) =
      ((l.map stripRow).zipIdx n).map (fun r => (ordinaryAt + r.2, r.1)) := by
  rw [List.zipIdx_map, List.map_map]
  rfl

/-- **The gate indices and the words every gate reads are the same for every
statement.** -/
theorem gates_shape (k k' : Nat → BitVec 64) : (gates k).map strip = (gates k').map strip := by
  unfold gates
  rw [List.map_append, List.map_append, List.map_map, List.map_map]
  have e := zipIdx_strip (ordinary k) 0
  have e' := zipIdx_strip (ordinary k') 0
  rw [ordinary_strip k k'] at e
  simp only [Function.comp_def]
  rw [e, e']

/-! ## The layout fact -/

/-- Every word a side reads is one of the 2^14 table words. -/
def SideFits (l : SlabLin) : Prop := ∀ x ∈ l.terms, x.1 < 16384
def RowFits (r : SlabAndRow) : Prop := SideFits r.a ∧ SideFits r.b ∧ SideFits r.c

/-- Distinct gate indices below 2^14, and every term reads a table word.
`P3ExitGraph.fits` evaluates this for the emitted graph on every build. -/
def Layout : Prop :=
  ((gates emitted).map (·.1)).Nodup ∧ ∀ g ∈ gates emitted, g.1 < 16384 ∧ RowFits g.2

theorem Layout.nodup (lay : Layout) (k : Nat → BitVec 64) : ((gates k).map (·.1)).Nodup := by
  have e : (gates k).map (·.1) = (gates emitted).map (·.1) := by
    have := congrArg (List.map (·.1)) (gates_shape k emitted)
    simpa [List.map_map, strip, Function.comp_def] using this
  rw [e]
  exact lay.1

theorem Layout.fits (lay : Layout) {k : Nat → BitVec 64} {g : Nat × SlabAndRow}
    (hg : g ∈ gates k) : g.1 < 16384 ∧ RowFits g.2 := by
  have hm : strip g ∈ (gates emitted).map strip := gates_shape k emitted ▸ List.mem_map_of_mem hg
  obtain ⟨g', hg', e⟩ := List.mem_map.1 hm
  simp only [strip, Prod.mk.injEq] at e
  obtain ⟨e1, ea, eb, ec⟩ := e
  obtain ⟨lt, fa, fb, fc⟩ := lay.2 g' hg'
  refine ⟨e1 ▸ lt, ?_, ?_, ?_⟩
  · intro x hx; exact fa x (ea ▸ hx)
  · intro x hx; exact fb x (eb ▸ hx)
  · intro x hx; exact fc x (ec ▸ hx)

/-! ## Gates by index -/

/-- Gate `g` of the ExitP graph for the statement projections `k`. -/
def rowAt (k : Nat → BitVec 64) (g : Nat) : SlabAndRow :=
  match (gates k).find? (·.1 == g) with
  | some x => x.2
  | none => zeroRow

theorem find_key {l : List (Nat × SlabAndRow)} (hl : (l.map (·.1)).Nodup) {g : Nat × SlabAndRow}
    (hg : g ∈ l) : l.find? (·.1 == g.1) = some g := by
  induction l with
  | nil => cases hg
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.find?_cons]
    rcases List.mem_cons.1 hg with rfl | hg
    · simp
    · by_cases e : x.1 = g.1
      · exact absurd (e ▸ List.mem_map_of_mem (f := (·.1)) hg) hl.1
      · rw [show (x.1 == g.1) = false from beq_false_of_ne e]
        exact ih hl.2 hg

theorem rowAt_mem (lay : Layout) {k : Nat → BitVec 64} {g : Nat × SlabAndRow} (hg : g ∈ gates k) :
    rowAt k g.1 = g.2 ∧ g.1 < 16384 := by
  refine ⟨?_, (lay.fits hg).1⟩
  unfold rowAt
  rw [find_key (lay.nodup k) hg]

theorem zeroRow_fits : RowFits zeroRow := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;> simp [zeroRow, SlabLin.zero] at hx

theorem rowAt_fits (lay : Layout) (k : Nat → BitVec 64) (g : Nat) : RowFits (rowAt k g) := by
  unfold rowAt
  split
  · rename_i x e
    exact (lay.fits (List.mem_of_find?_eq_some e)).2
  · exact zeroRow_fits

/-! ## Bit forms -/

variable {R : Type} [LawfulIntegralDomain R]

theorem linBit_linear {l : SlabLin} (h : SideFits l) (b : Nat) (hb : b < 64) :
    Linear (2 ^ 20) (linBit (R := R) l b) := by
  refine Linear.total l.terms fun x hx => ?_
  unfold termBit
  cases e : opBit x.2 b with
  | none => exact Linear.null
  | some s =>
    have := opBit_lt x.2 b hb s e
    have := h x hx
    exact Linear.coord (by omega)

/-- Mask field `j`: 192 table bits from word `maskAt + 4 j`, weighted by the basis. -/
def maskField (basis : Nat → R) (j : Nat) (t : Nat → R) : R :=
  ((List.range 192).map fun k =>
    mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64))).foldr add zero

theorem maskField_linear (basis : Nat → R) {j : Nat} (hj : j < 65) :
    Linear (2 ^ 20) (maskField basis j) := by
  refine Linear.total (f := fun k t => mul (basis k) (t (64 * (maskAt + 4 * j + k / 64) + k % 64)))
    (List.range 192) fun k hk => ?_
  have hk := List.mem_range.1 hk
  have hm : maskAt = 15872 := rfl
  have lt : 64 * (maskAt + 4 * j + k / 64) + k % 64 < 2 ^ 20 := by
    rw [hm, show (2 : Nat) ^ 20 = 1048576 from rfl]
    omega
  exact (Linear.coord lt).times (basis k)

/-- Round zero sends five free coefficients and later rounds three. Their
masks are fields 3 to 7, then three per round, up to field 64. -/
def roundMask (basis : Nat → R) (i : Nat) : Mask R :=
  if i = 0 then
    (maskField basis 3, [maskField basis 4, maskField basis 5, maskField basis 6, maskField basis 7])
  else if i < 20 then
    (maskField basis (5 + 3 * i), [maskField basis (6 + 3 * i), maskField basis (7 + 3 * i)])
  else (fun _ => zero, [])

theorem roundMask_linear (basis : Nat → R) (i : Nat) : (roundMask basis i).Linear (2 ^ 20) := by
  have field : ∀ j, j < 65 → Linear (2 ^ 20) (maskField basis j) :=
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
    by_cases hi : i < 20
    · rw [ite_eq_left hi]
      refine ⟨field (5 + 3 * i) (by omega), fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact field (6 + 3 * i) (by omega)
      · exact field (7 + 3 * i) (by omega)
    · rw [ite_eq_right hi]
      exact ⟨Linear.null, fun f hf => by cases hf⟩

/-! ## The program -/

/-- The ExitP gate bits and masks for a statement. Bit `i` belongs to gate
`i / 64`. Fields 0, 1 and 2 mask the three endpoint readings. -/
def system (basis : Nat → R) (pub : List (BitVec 64)) : Affine R where
  ca i := constBit (rowAt (projections pub) (i / 64)).a (i % 64)
  cb i := constBit (rowAt (projections pub) (i / 64)).b (i % 64)
  cc i := constBit (rowAt (projections pub) (i / 64)).c (i % 64)
  la i := linBit (rowAt (projections pub) (i / 64)).a (i % 64)
  lb i := linBit (rowAt (projections pub) (i / 64)).b (i % 64)
  lc i := linBit (rowAt (projections pub) (i / 64)).c (i % 64)
  mua := maskField basis 0
  mub := maskField basis 1
  muc := maskField basis 2
  masks := roundMask basis

theorem lawful (lay : Layout) (basis : Nat → R) (pub : List (BitVec 64)) :
    (system basis pub).Lawful 20 where
  la i := linBit_linear (rowAt_fits lay _ _).1 _ (Nat.mod_lt _ (by decide))
  lb i := linBit_linear (rowAt_fits lay _ _).2.1 _ (Nat.mod_lt _ (by decide))
  lc i := linBit_linear (rowAt_fits lay _ _).2.2 _ (Nat.mod_lt _ (by decide))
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

/-- **`Laws` for the ExitP program** with twenty gate variables, at every
table and for every statement. `lay` is evaluated by `P3ExitGraph.fits`. -/
theorem laws (two : ∀ x : R, add x x = zero) (lay : Layout) (basis : Nat → R)
    (pub : List (BitVec 64)) (z : Nat → R) : Laws (system basis pub).program z 20 :=
  Affine.laws two _ 20 (lawful lay basis pub) z

/-! ## From gate bits back to the graph -/

private theorem bool_gate (a b c : Bool)
    (h : add (mul (bitVal a) (bitVal b)) (bitVal c) = (zero : R)) : ((a && b) ^^ c) = false := by
  have ne : (one : R) ≠ zero := fun e => LawfulIntegralDomain.zero_ne_one e.symm
  cases a <;> cases b <;> cases c <;>
    first
      | rfl
      | (exfalso; apply ne; simpa [bitVal, mul_zero, zero_mul, mul_one, add_zero, zero_add] using h)

/-- **If every gate bit vanishes on a table of bits, the table of words
satisfies the ExitP graph.** `hz` says the committed shares add up to the
bits of `w`. -/
theorem sat_of_defect (two : ∀ x : R, add x x = zero) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (lay : Layout) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w)
    (h : ∀ i, i < 2 ^ 20 → defect (system basis pub).program z i = zero) : Sat pub w := by
  refine ⟨hp, fun g hg => ?_⟩
  obtain ⟨e, lt⟩ := rowAt_mem lay hg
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

/-- **Interactive soundness of the ExitP prefix for the emitted graph.** Draw
the 63 challenges from a duplicate-free list `S` in a field of characteristic
two. If the committed bit table does not satisfy the ExitP gates for the
statement, at most `125 |S|^62` challenge tuples pass every check with an
authenticated opening, plus those on which the opening itself is false.

Hypotheses and who owes them: `lay` is evaluated by `P3ExitGraph.fits`.
`hz`, that the committed table is a table of bits, is a property of the
binary commitment. `O` is any opening procedure, and its error is the last
term. That the verifier's final evaluation is the multilinear extension of
`(system basis pub).program.weight` is a statement about the Rust and EVM
evaluators which nothing here proves. -/
theorem sound (two : ∀ x : R, add x x = zero) {S : List R} (hS : S.Nodup) (basis : Nat → R)
    {pub : List (BitVec 64)} (hp : pub.length = 44) (lay : Layout) (w : Nat → BitVec 64)
    (z : Nat → R) (hz : logical z = bits w) (A : Strategy R) (O : Opening R)
    (bad : ¬ Sat pub w) :
    ((tuples S 63).filter (authenticated (system basis pub).program A O 20)).length * S.length ≤
      125 * S.length ^ 63 + ((tuples S 63).filter (falseOpening z O 20)).length * S.length :=
  exit_or_pcs two hS (laws two lay basis pub z) A O (Classical.byContradiction fun none =>
    bad (sat_of_defect two basis hp lay w z hz fun i hi =>
      Classical.byContradiction fun ne => none ⟨i, hi, ne⟩))

end Dreggference.Evm.P3ExitProgram

open Dreggference.Evm.P3ExitProgram in
#assert_std_axioms laws sat_of_defect sound gates_shape
