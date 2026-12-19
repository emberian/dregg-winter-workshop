import Dsig.Spine.WiringBlocks
import Dsig.Verifier.WiringSums

/-! # `Dsig.Verifier.WiringSpec`: the wiring weight of a slab key as its expanded constraint list

`dsig_slab::wiring::Wiring` (`dsig-v2/crates/dsig-slab/src/wiring.rs`) keeps a key's copy and
constant constraints in nine compact lists and in port-copy families (`Fam`), and its verifier never
expands them: it places each list (each strided descriptor, each word slice, each family) as an
aligned block of a constraint index space
(`place_compact_blocks`), draws `r` over that space, and evaluates the weight `W~(ρ)` and the
target block by block (`eval_weight_at_rho`, `target`). `Dsig.Spine.Wiring` states the weighting
and its soundness for a flat list of bit constraints. This module connects the two.

* `Wiring`: `bitVars`, the nine lists and the families; `Wiring.ok`, what `validate_bounds` and the placement
  require; `Wiring.Holds`, what the lists say of a table of bits (as `Wiring::holds`).
* `Wiring.place`: the blocks and the variables `μ` of the index space, as `weights_in` makes them.
  In the compact mode it is `place_compact_blocks`: one item per non-empty list and per strided
  descriptor or slice with `count > 0 ∧ width > 0`, sorted by variables descending with ties in
  `BlockKind` order (a stable sort of items listed in that order), placed at consecutive bases.
  The legacy mode (only `equal` and `fixed` populated) is not the compact placement of those two
  lists: there constraint `i` of `equal ++ fixed` has weight `eq(r, i)` with
  `μ = ceil_log2(|equal| + |fixed|)`. Here it is one block of kind `flat` at base `0` with `μ`
  instance variables and no bit variables, whose `hiScale` is `eq([], 0) = 1`.
* `Wiring.constraints`: the expanded list of bit constraints, of length `2 ^ μ`. Index
  `base + 2 ^ bVars · k + b` of a placed block holds instance `k`, bit `b` (a `.equal p q` for a
  copy, a `.fixed p c` for a constant bit `c ∈ {0, 1}`); every other index holds `.equal 0 0`.
* `Wiring.weightAt` and `Wiring.target`: per placed block, `hiScale` times the block's sum, the
  sums written with `Dsig.Verifier.WiringSums.stridedSide` and the one-run case `runSum`.

The theorems:

* `holds_iff`: under `W.ok`, the lists hold of a table exactly when every expanded constraint
  holds of it.
* `weightAt_eq`: in characteristic two, `W.weightAt r ρ = Σ_{x < 2^bitVars} W_r(x) eq(ρ, x)` for the
  expanded list's weight `W_r = wiringWeight W.constraints r`, so (`weightAt_eq_mle`) the block sums
  are the multilinear extension of the weight table at `ρ`.
* `target_eq`: `W.target r = wiringTarget W.constraints r`.
* `sum_eq_target_count`: if the lists fail on a table, the drawn `r` at which
  `Σ_x W_r(x) m(x)` equals the target the verifier computes are at most `μ / |S|` of `S^μ`
  (`wiring_zero_test` and `wiring_rearrangement` at the expanded list, every hypothesis
  discharged from `W.ok`). The per-block step (`wiring_blocks_sound`) needs the layout's cover
  and the fact that `W_r` vanishes off the touched blocks; neither is stated here yet.

`W.ok` is decidable, so a verifier can check it; the Rust checks it in `validate_bounds` and
`place_compact_blocks` (which also refuse a recipe-bound legacy key, not modelled here).

Where this and the Rust differ in form: the Rust evaluates word kinds as
`eq(r_<6, ρ_<6) · Σ_k e_k eq(ρ_≥6, word)`, subword runs through `eval_bit_run_dp`, strided sides
through the carry automata, and constants' targets bit-major (`target_words_xor`); those are the
same polynomials, which is what the compiled kernels prove against `stridedSide` and `runSum`. -/

namespace Dsig.Verifier.WiringSpec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.Wiring (Constraint constraintWeight constraintTarget wiringWeight wiringTarget
  wb_sumTo_single defects wiring_rearrangement wiring_zero_test length_of_mem_tuples)
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow eqVec_eq_eqTab
  sumTo_comm_local sumTo_mul_right_local)
open Dsig.Verifier.WiringSums (stridedSide)

set_option autoImplicit false

/-! ## The lists -/

/-- `wiring::StridedCopy`: bit `src + k · srcStride + b` equals bit `dst + k · dstStride + b`
for `k < count`, `b < width`. -/
structure StridedCopy where
  src : Nat
  srcStride : Nat
  dst : Nat
  dstStride : Nat
  count : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- `wiring::StridedZero`: bit `start + k · stride + b` is zero for `k < count`, `b < width`. -/
structure StridedZero where
  start : Nat
  stride : Nat
  count : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- `wiring::FixedWordSlice`: word `start / 64 + k · strideWords` holds `values[k]`. -/
structure WordSlice where
  start : Nat
  strideWords : Nat
  values : List Nat
  deriving DecidableEq, Repr

/-- `wiring::CopyFamily`: one template group's port copies. For instance `i < n` and port
`p < |ports|`, the `w` bits from `src i p = (off_p + i · stride_p) · 2^gs` equal the `w` bits from
`dst i p = (d0 + i · 2^pq + p) · 2^gd`: a coprocessor's ports read off its witness words at
`ports[p] = (off_p, stride_p)` (units of `2^gs` bits) and placed at consecutive units of its
instances' slots (`2^pq` units of `2^gd` bits a slot). Its constraints are numbered by
`(instance, port)`: port `p` of instance `i` is record `p + 2^pv · i` of the family's block
(`pv = ceil_log2 |ports|`), its bits the record's six low index variables. -/
structure Fam where
  /-- Instances. -/
  n : Nat
  /-- Bits a port copies. -/
  w : Nat
  /-- The witness side's unit, `2^gs` bits. -/
  gs : Nat
  /-- The slot side's unit, `2^gd` bits. -/
  gd : Nat
  /-- Per port `(off, stride)`: instance `i` reads witness unit `off + i·stride`. -/
  ports : List (Nat × Nat)
  /-- Instance `0`'s port `0` slot unit. -/
  d0 : Nat
  /-- An instance's slot is `2^pq` slot units. -/
  pq : Nat
  deriving DecidableEq, Repr

def Fam.off (f : Fam) (p : Nat) : Nat := (f.ports.getD p (0, 0)).1
def Fam.stride (f : Fam) (p : Nat) : Nat := (f.ports.getD p (0, 0)).2

/-- The bit position instance `i`'s port `p` copies from. -/
def Fam.src (f : Fam) (i p : Nat) : Nat := (f.off p + i * f.stride p) * 2 ^ f.gs

/-- The bit position it copies to. -/
def Fam.dst (f : Fam) (i p : Nat) : Nat := (f.d0 + i * 2 ^ f.pq + p) * 2 ^ f.gd

/-- `wiring::Wiring` and the one layout fact its verifier reads, `bitVars`
(`Layout::bit_vars`, the table has `2 ^ bitVars` bits). Constants are `Nat`s read bit by bit
with `Nat.testBit`; `subwordFixed` values are kept unmasked, as the Rust keeps them. -/
structure Wiring where
  bitVars : Nat
  equal : List (Nat × Nat) := []
  fixed : List (Nat × Bool) := []
  /-- `(srcWord, dstWord)`, bit `= word · 64`. -/
  wordCopies : List (Nat × Nat) := []
  /-- `(word, value)`. -/
  fixedWords : List (Nat × Nat) := []
  /-- `(p, q, len)`. -/
  subwordCopies : List (Nat × Nat × Nat) := []
  /-- `(p, value, len)`. -/
  subwordFixed : List (Nat × Nat × Nat) := []
  stridedCopies : List StridedCopy := []
  stridedZeros : List StridedZero := []
  slices : List WordSlice := []
  families : List Fam := []
  deriving DecidableEq, Repr

/-- `ceil_log2(n) = n.max(1).next_power_of_two().trailing_zeros()`. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · simp only [Nat.pow_zero]; omega
  · have := @Nat.lt_log2_self (n - 1)
    omega

#guard (List.range 130).all fun n => n ≤ 2 ^ ceilLog2 n && (n ≤ 1 || 2 ^ (ceilLog2 n - 1) < n)
#guard [0, 1, 2, 3, 64, 65].map ceilLog2 == [0, 0, 1, 2, 6, 7]

/-- `CopyFamily::port_vars`: the record index's port variables. -/
def Fam.pv (f : Fam) : Nat := ceilLog2 f.ports.length

/-- The record index's instance variables. -/
def Fam.iv (f : Fam) : Nat := ceilLog2 f.n

/-- What the lists say of a table of bits `m`, as `Wiring::holds` reads them (its bounds checks
are `Wiring.ok`). A word `w` is bits `64 w .. 64 w + 63`, least significant first. -/
def Wiring.Holds (W : Wiring) (m : Nat → Bool) : Prop :=
  (∀ e ∈ W.equal, m e.1 = m e.2) ∧
  (∀ e ∈ W.fixed, m e.1 = e.2) ∧
  (∀ e ∈ W.wordCopies, ∀ b, b < 64 → m (e.1 * 64 + b) = m (e.2 * 64 + b)) ∧
  (∀ e ∈ W.fixedWords, ∀ b, b < 64 → m (e.1 * 64 + b) = e.2.testBit b) ∧
  (∀ e ∈ W.subwordCopies, ∀ b, b < e.2.2 → m (e.1 + b) = m (e.2.1 + b)) ∧
  (∀ e ∈ W.subwordFixed, ∀ b, b < e.2.2 → m (e.1 + b) = e.2.1.testBit b) ∧
  (∀ s ∈ W.stridedCopies, ∀ k, k < s.count → ∀ b, b < s.width →
    m (s.src + k * s.srcStride + b) = m (s.dst + k * s.dstStride + b)) ∧
  (∀ s ∈ W.stridedZeros, ∀ k, k < s.count → ∀ b, b < s.width →
    m (s.start + k * s.stride + b) = false) ∧
  (∀ s ∈ W.slices, ∀ k, k < s.values.length → ∀ b, b < 64 →
    m ((s.start / 64 + k * s.strideWords) * 64 + b) = (s.values.getD k 0).testBit b) ∧
  (∀ f ∈ W.families, ∀ i, i < f.n → ∀ p, p < f.ports.length → ∀ b, b < f.w →
    m (f.src i p + b) = m (f.dst i p + b))

/-! ## The constraint index space -/

/-- `wiring::BlockKind`, in its order, and `flat`: the legacy mode's single block
(`equal ++ fixed`). -/
inductive Kind where
  | flat
  | legacyEqual
  | legacyFixed
  | wordCopies
  | fixedWords
  | subwordCopies
  | subwordFixed
  | stridedCopy (i : Nat)
  | stridedZero (i : Nat)
  | slice (i : Nat)
  | family (i : Nat)
  deriving DecidableEq, Repr

/-- The kinds whose instances are single bits (no bit variables). -/
def Kind.bitLevel : Kind → Bool
  | .flat | .legacyEqual | .legacyFixed => true
  | _ => false

/-- An unplaced block: its kind, bit variables (low) and instance variables (above them). -/
structure Item where
  kind : Kind
  bVars : Nat
  kVars : Nat
  deriving DecidableEq, Repr

def Item.vars (it : Item) : Nat := it.bVars + it.kVars

/-- A placed block: `PlacedBlock` with its base in the index space. -/
structure Placed where
  kind : Kind
  bVars : Nat
  kVars : Nat
  base : Nat
  deriving DecidableEq, Repr

def Placed.vars (P : Placed) : Nat := P.bVars + P.kVars

/-- `Wiring::is_legacy_flat`. -/
def Wiring.legacyFlat (W : Wiring) : Bool :=
  W.wordCopies.isEmpty && W.fixedWords.isEmpty && W.subwordCopies.isEmpty && W.subwordFixed.isEmpty
    && W.stridedCopies.isEmpty && W.stridedZeros.isEmpty && W.slices.isEmpty && W.families.isEmpty

/-- One item if the list is non-empty. -/
def opt (empty : Bool) (it : Item) : List Item := if empty then [] else [it]

/-- The items of a list of descriptors: entry `i` gives one when `g i` does. -/
def pick {α : Type} (l : List α) (g : Nat → α → Option Item) : List Item :=
  (List.range l.length).filterMap fun i => match l[i]? with
    | some s => g i s
    | none => none

/-- `place_compact_blocks`'s items, in `BlockKind` order. -/
def Wiring.items (W : Wiring) : List Item :=
  opt W.equal.isEmpty ⟨.legacyEqual, 0, ceilLog2 W.equal.length⟩ ++
  (opt W.fixed.isEmpty ⟨.legacyFixed, 0, ceilLog2 W.fixed.length⟩ ++
  (opt W.wordCopies.isEmpty ⟨.wordCopies, 6, ceilLog2 W.wordCopies.length⟩ ++
  (opt W.fixedWords.isEmpty ⟨.fixedWords, 6, ceilLog2 W.fixedWords.length⟩ ++
  (opt W.subwordCopies.isEmpty ⟨.subwordCopies, 6, ceilLog2 W.subwordCopies.length⟩ ++
  (opt W.subwordFixed.isEmpty ⟨.subwordFixed, 6, ceilLog2 W.subwordFixed.length⟩ ++
  (pick W.stridedCopies (fun i s => if 0 < s.count ∧ 0 < s.width then
      some ⟨.stridedCopy i, ceilLog2 s.width, ceilLog2 s.count⟩ else none) ++
  (pick W.stridedZeros (fun i s => if 0 < s.count ∧ 0 < s.width then
      some ⟨.stridedZero i, ceilLog2 s.width, ceilLog2 s.count⟩ else none) ++
  (pick W.slices (fun i s => if s.values ≠ [] then
      some ⟨.slice i, 6, ceilLog2 s.values.length⟩ else none) ++
  pick W.families (fun i f => if 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w then
      some ⟨.family i, 6, f.pv + f.iv⟩ else none)))))))))

/-- The blocks in placement order: in the compact mode the items sorted by variables
descending (`List.mergeSort` is stable, so ties stay in `BlockKind` order, as the Rust's
`then_with(kind)`); in the legacy mode the one `flat` block. -/
def Wiring.plan (W : Wiring) : List Item :=
  if W.legacyFlat then [⟨.flat, 0, ceilLog2 (W.equal.length + W.fixed.length)⟩]
  else W.items.mergeSort fun a b => decide (b.vars ≤ a.vars)

/-- The number of indices the blocks take, the final `cursor`. -/
def sizeSum : List Item → Nat
  | [] => 0
  | it :: rest => 2 ^ it.vars + sizeSum rest

/-- Place the blocks at consecutive bases from `c`. -/
def layoutFrom : Nat → List Item → List Placed
  | _, [] => []
  | c, it :: rest => ⟨it.kind, it.bVars, it.kVars, c⟩ :: layoutFrom (c + 2 ^ it.vars) rest

/-- The variables of the index space: `ceil_log2(|equal| + |fixed|)` in the legacy mode,
`ceil_log2(max(cursor, 1))` in the compact mode. -/
def Wiring.mu (W : Wiring) : Nat :=
  if W.legacyFlat then ceilLog2 (W.equal.length + W.fixed.length)
  else ceilLog2 (max (sizeSum W.plan) 1)

/-- `place_compact_blocks` (and the legacy mode's one block): the placed blocks and `μ`. -/
def Wiring.place (W : Wiring) : List Placed × Nat := (layoutFrom 0 W.plan, W.mu)

/-- What `Wiring::validate_bounds` requires (the table has `2 ^ bitVars` bits and
`2 ^ (bitVars - 6)` words; the verifier reads `ρ[6..]`, so `6 ≤ bitVars`), what makes the
constants `u64`s, and that `place_compact_blocks` succeeds (no block above 62 variables, the
cursor's next power of two fits in a `usize`). -/
def Wiring.ok (W : Wiring) : Prop :=
  6 ≤ W.bitVars ∧
  (∀ e ∈ W.equal, e.1 < 2 ^ W.bitVars ∧ e.2 < 2 ^ W.bitVars) ∧
  (∀ e ∈ W.fixed, e.1 < 2 ^ W.bitVars) ∧
  (∀ e ∈ W.wordCopies, e.1 < 2 ^ (W.bitVars - 6) ∧ e.2 < 2 ^ (W.bitVars - 6)) ∧
  (∀ e ∈ W.fixedWords, e.1 < 2 ^ (W.bitVars - 6) ∧ e.2 < 2 ^ 64) ∧
  (∀ e ∈ W.subwordCopies, 1 ≤ e.2.2 ∧ e.2.2 ≤ 64 ∧ e.1 + e.2.2 ≤ 2 ^ W.bitVars ∧
    e.2.1 + e.2.2 ≤ 2 ^ W.bitVars) ∧
  (∀ e ∈ W.subwordFixed, 1 ≤ e.2.2 ∧ e.2.2 ≤ 64 ∧ e.1 + e.2.2 ≤ 2 ^ W.bitVars ∧ e.2.1 < 2 ^ 64) ∧
  (∀ s ∈ W.stridedCopies, s.count = 0 ∨ s.width = 0 ∨
    ((s.count - 1) * s.srcStride + s.src + s.width ≤ 2 ^ W.bitVars ∧
      (s.count - 1) * s.dstStride + s.dst + s.width ≤ 2 ^ W.bitVars)) ∧
  (∀ s ∈ W.stridedZeros, s.count = 0 ∨ s.width = 0 ∨
    (s.count - 1) * s.stride + s.start + s.width ≤ 2 ^ W.bitVars) ∧
  (∀ s ∈ W.slices, s.start % 64 = 0 ∧
    (s.values = [] ∨ (s.values.length - 1) * s.strideWords + s.start / 64 < 2 ^ (W.bitVars - 6)) ∧
    ∀ v ∈ s.values, v < 2 ^ 64) ∧
  (∀ f ∈ W.families, 0 < f.n ∧ f.ports ≠ [] ∧ 1 ≤ f.w ∧ f.w ≤ 64 ∧ f.gs < 64 ∧ f.gd < 64 ∧
    f.pq < 64 ∧ (∀ p, p < f.ports.length → f.src (f.n - 1) p + f.w ≤ 2 ^ W.bitVars) ∧
    f.dst (f.n - 1) (f.ports.length - 1) + f.w ≤ 2 ^ W.bitVars) ∧
  (W.legacyFlat = true ∨ ((∀ it ∈ W.plan, it.vars ≤ 62) ∧ sizeSum W.plan ≤ 2 ^ 63))

instance (W : Wiring) : Decidable W.ok := by unfold Wiring.ok; infer_instance

/-! ## The expansion -/

/-- One instance of a block: a run of `width` bits from `pos`, equal to the run from `dst` (a
copy) or to the low `width` bits of `value` (a constant). -/
structure Run where
  pos : Nat
  dst : Option Nat
  width : Nat
  value : Nat

def copyRun (p q w : Nat) : Run := ⟨p, some q, w, 0⟩
def constRun (p v w : Nat) : Run := ⟨p, none, w, v⟩

/-- A record that holds no constraint. -/
def noRun : Run := ⟨0, some 0, 0, 0⟩

/-- Record `k` of a family's block: port `k mod 2^pv` of instance `k / 2^pv`, or nothing for a
port past the family's (`CopyFamily::records`). -/
def Fam.recRun (f : Fam) (k : Nat) : Run :=
  if k % 2 ^ f.pv < f.ports.length then
    copyRun (f.src (k / 2 ^ f.pv) (k % 2 ^ f.pv)) (f.dst (k / 2 ^ f.pv) (k % 2 ^ f.pv)) f.w
  else noRun

/-- The instances of each kind, in instance order: instance `k` of a block is entry `k` of its
list (of `equal ++ fixed` for `flat`), or the `k`-th run of a strided descriptor or slice. -/
def Wiring.runs (W : Wiring) : Kind → List Run
  | .flat => W.equal.map (fun e => copyRun e.1 e.2 1)
      ++ W.fixed.map (fun e => constRun e.1 (if e.2 then 1 else 0) 1)
  | .legacyEqual => W.equal.map fun e => copyRun e.1 e.2 1
  | .legacyFixed => W.fixed.map fun e => constRun e.1 (if e.2 then 1 else 0) 1
  | .wordCopies => W.wordCopies.map fun e => copyRun (e.1 * 64) (e.2 * 64) 64
  | .fixedWords => W.fixedWords.map fun e => constRun (e.1 * 64) e.2 64
  | .subwordCopies => W.subwordCopies.map fun e => copyRun e.1 e.2.1 e.2.2
  | .subwordFixed => W.subwordFixed.map fun e => constRun e.1 e.2.1 e.2.2
  | .stridedCopy i => match W.stridedCopies[i]? with
    | some s => (List.range s.count).map fun k =>
        copyRun (s.src + k * s.srcStride) (s.dst + k * s.dstStride) s.width
    | none => []
  | .stridedZero i => match W.stridedZeros[i]? with
    | some s => (List.range s.count).map fun k => constRun (s.start + k * s.stride) 0 s.width
    | none => []
  | .slice i => match W.slices[i]? with
    | some s => (List.range s.values.length).map fun k =>
        constRun (s.start / 64 * 64 + k * (s.strideWords * 64)) (s.values.getD k 0) 64
    | none => []
  | .family i => match W.families[i]? with
    | some f => (List.range (2 ^ f.pv * f.n)).map f.recRun
    | none => []

section Expansion

variable {F : Type} [LawfulCommRing F]

/-- Bit `b` of a run as a constraint; `.equal 0 0` past its width. -/
def Run.at (u : Run) (b : Nat) : Constraint F :=
  if b < u.width then
    match u.dst with
    | some d => .equal (u.pos + b) (d + b)
    | none => .fixed (u.pos + b) (bitVal (u.value.testBit b))
  else .equal 0 0

/-- Offset `y` of a placed block: instance `y / 2^bVars`, bit `y % 2^bVars`. -/
def Wiring.localAt (W : Wiring) (P : Placed) (y : Nat) : Constraint F :=
  match (W.runs P.kind)[y / 2 ^ P.bVars]? with
  | some u => u.at (y % 2 ^ P.bVars)
  | none => .equal 0 0

def Wiring.blockList (W : Wiring) (P : Placed) : List (Constraint F) :=
  (List.range (2 ^ P.vars)).map (W.localAt P)

/-- The expanded constraint list: the placed blocks in order, then `.equal 0 0` up to `2 ^ μ`. -/
def Wiring.constraints (W : Wiring) : List (Constraint F) :=
  W.place.1.flatMap W.blockList ++ List.replicate (2 ^ W.place.2 - sizeSum W.plan) (.equal 0 0)

end Expansion

/-! ## The block sums the verifier evaluates -/

section Sums

variable {F : Type} [LawfulCommRing F]

/-- `Σ_i x_i` over a list. -/
def sumList : List F → F
  | [] => zero
  | a :: l => add a (sumList l)

/-- `Σ_{i < |l|} f(i, l[i])`. -/
def sumIdx {α : Type} (l : List α) (f : Nat → α → F) : F :=
  sumTo (fun i => match l[i]? with | some a => f i a | none => zero) l.length

/-- `Σ_{b < width} eq(rb, b) · eq(ρ, pos + b)`: one run, the `count = 1` case of `stridedSide`
(`runSum_eq_stridedSide`). -/
def runSum (rb ρ : List F) (pos width : Nat) : F :=
  sumTo (fun b => mul (eqVec rb b) (eqVec ρ (pos + b))) width

/-- `Σ_{b < width, bit b of value} eq(rb, b)`. -/
def bitsSum (rb : List F) (value width : Nat) : F :=
  sumTo (fun b => if value.testBit b then eqVec rb b else zero) width

/-- `hi_scale = eq(r[vars..], base >> vars)`. -/
def Placed.hiScale (P : Placed) (r : List F) : F := eqVec (r.drop P.vars) (P.base / 2 ^ P.vars)

/-- `r_k = r[bVars..vars]`. -/
def Placed.rk (P : Placed) (r : List F) : List F := (r.drop P.bVars).take P.kVars

/-- `r_b = r[..bVars]`. -/
def Placed.rb (P : Placed) (r : List F) : List F := r.take P.bVars

/-- A block's sum at `ρ` (`eval_weight_at_rho`'s arm for the kind), with `rk`, `rb` the block's
instance and bit coordinates of `r`:
`Σ_k eq(rk, k) (eq(ρ, p_k) + eq(ρ, q_k))` for `equal` (`LegacyEqual`), `Σ_k eq(rk, k) eq(ρ, p_k)` for
`fixed` (`LegacyFixed`), both with `fixed` after `equal` for `flat` (`eval_weight_at_rho_legacy`);
`Σ_k eq(rk, k) (runSum(64 w_k) + runSum(64 w'_k))` for word copies (`WordCopies`, Rust:
`eq_r6_rho6 · Σ_k e_k (eq(ρ_≥6, w_k) + eq(ρ_≥6, w'_k))`), and likewise for `FixedWords`,
`SubwordCopies`, `SubwordFixed` (Rust: `run_at` of the `eval_bit_run_dp` pair); `stridedSide` for
`StridedCopy` (both sides), `StridedZero` and `FixedWordSlice` (Rust: `side`, `eval_strided_side`,
`eval_affine_sum`). -/
def Wiring.contrib (W : Wiring) (K : Kind) (rk rb ρ : List F) : F :=
  match K with
  | .flat => add (sumIdx W.equal fun k e => mul (eqVec rk k) (add (eqVec ρ e.1) (eqVec ρ e.2)))
      (sumIdx W.fixed fun k e => mul (eqVec rk (W.equal.length + k)) (eqVec ρ e.1))
  | .legacyEqual => sumIdx W.equal fun k e => mul (eqVec rk k) (add (eqVec ρ e.1) (eqVec ρ e.2))
  | .legacyFixed => sumIdx W.fixed fun k e => mul (eqVec rk k) (eqVec ρ e.1)
  | .wordCopies => sumIdx W.wordCopies fun k e =>
      mul (eqVec rk k) (add (runSum rb ρ (e.1 * 64) 64) (runSum rb ρ (e.2 * 64) 64))
  | .fixedWords => sumIdx W.fixedWords fun k e => mul (eqVec rk k) (runSum rb ρ (e.1 * 64) 64)
  | .subwordCopies => sumIdx W.subwordCopies fun k e =>
      mul (eqVec rk k) (add (runSum rb ρ e.1 e.2.2) (runSum rb ρ e.2.1 e.2.2))
  | .subwordFixed => sumIdx W.subwordFixed fun k e => mul (eqVec rk k) (runSum rb ρ e.1 e.2.2)
  | .stridedCopy i => match W.stridedCopies[i]? with
    | some s => add (stridedSide rk rb ρ s.src s.srcStride s.count s.width)
        (stridedSide rk rb ρ s.dst s.dstStride s.count s.width)
    | none => zero
  | .stridedZero i => match W.stridedZeros[i]? with
    | some s => stridedSide rk rb ρ s.start s.stride s.count s.width
    | none => zero
  | .slice i => match W.slices[i]? with
    | some s => stridedSide rk rb ρ (s.start / 64 * 64) (s.strideWords * 64) s.values.length 64
    | none => zero
  | .family i => match W.families[i]? with
    | some f => sumTo (fun i => sumTo (fun p => mul (eqVec rk (p + 2 ^ f.pv * i))
        (add (runSum rb ρ (f.src i p) f.w) (runSum rb ρ (f.dst i p) f.w))) f.ports.length) f.n
    | none => zero

/-- `W~(ρ)` as `eval_weight_at_rho` computes it: per placed block, `hiScale` times the block's
sum. -/
def Wiring.weightAt (W : Wiring) (r ρ : List F) : F :=
  sumList (W.place.1.map fun P => mul (P.hiScale r) (W.contrib P.kind (P.rk r) (P.rb r) ρ))

/-- A block's share of the target (`target`'s arm for the kind): the weights of its constant
bits equal to one. Per instance `k`, `eq(rk, k) · Σ_{set bits b} eq(rb, b)`; the Rust
(`target_words_xor`) sums the same terms bit-major, and masks `subword_fixed` values to their
length, which reading only bits `b < len` does here. -/
def Wiring.targetContrib (W : Wiring) (K : Kind) (rk rb : List F) : F :=
  match K with
  | .flat => sumIdx W.fixed fun k e => if e.2 then eqVec rk (W.equal.length + k) else zero
  | .legacyFixed => sumIdx W.fixed fun k e => if e.2 then eqVec rk k else zero
  | .fixedWords => sumIdx W.fixedWords fun k e => mul (eqVec rk k) (bitsSum rb e.2 64)
  | .subwordFixed => sumIdx W.subwordFixed fun k e => mul (eqVec rk k) (bitsSum rb e.2.1 e.2.2)
  | .slice i => match W.slices[i]? with
    | some s => sumIdx s.values fun k v => mul (eqVec rk k) (bitsSum rb v 64)
    | none => zero
  | _ => zero

/-- `Wiring::target`: `Σ_{constant bits equal to one} e_i`, per placed block. -/
def Wiring.target (W : Wiring) (r : List F) : F :=
  sumList (W.place.1.map fun P => mul (P.hiScale r) (W.targetContrib P.kind (P.rk r) (P.rb r)))

end Sums

/-! ## Sums over lists -/

section SumLemmas

variable {F : Type} [LawfulCommRing F]

theorem ite_eq_right_of_not' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

theorem ite_eq_left_of' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

/-- Terms from `m` to `N ≥ m` that vanish do not contribute. -/
theorem sumTo_le_ext (g : Nat → F) (m N : Nat) (h : m ≤ N) (hz : ∀ k, m ≤ k → k < N → g k = zero) :
    sumTo g N = sumTo g m := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumTo_add_len, sumTo_eq_zero _ (fun l hl => hz _ (Nat.le_add_right _ _) (by omega)), add_zero]

theorem sumList_map_congr {α : Type} (l : List α) (f g : α → F) (h : ∀ a ∈ l, f a = g a) :
    sumList (l.map f) = sumList (l.map g) := by
  rw [List.map_congr_left h]

theorem sumIdx_congr {α : Type} (l : List α) (f g : Nat → α → F)
    (h : ∀ i a, l[i]? = some a → f i a = g i a) : sumIdx l f = sumIdx l g :=
  sumTo_congr _ fun i _ => by
    cases hi : l[i]? with
    | none => rfl
    | some a => exact h i a hi

theorem sumIdx_eq_zero {α : Type} (l : List α) (f : Nat → α → F)
    (h : ∀ i a, l[i]? = some a → f i a = zero) : sumIdx l f = zero :=
  sumTo_eq_zero _ fun i _ => by
    cases hi : l[i]? with
    | none => rfl
    | some a => exact h i a hi

theorem sumIdx_append {α : Type} (l₁ l₂ : List α) (f : Nat → α → F) :
    sumIdx (l₁ ++ l₂) f = add (sumIdx l₁ f) (sumIdx l₂ fun i a => f (l₁.length + i) a) := by
  unfold sumIdx
  rw [List.length_append, sumTo_add_len]
  congr 1
  · exact sumTo_congr _ fun i hi => by rw [List.getElem?_append_left hi]
  · exact sumTo_congr _ fun i _ => by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem sumIdx_map {α β : Type} (l : List α) (g : α → β) (f : Nat → β → F) :
    sumIdx (l.map g) f = sumIdx l fun i a => f i (g a) := by
  unfold sumIdx
  rw [List.length_map]
  exact sumTo_congr _ fun i _ => by
    rw [List.getElem?_map]
    cases l[i]? <;> rfl

theorem sumIdx_range (n : Nat) (f : Nat → Nat → F) :
    sumIdx (List.range n) f = sumTo (fun i => f i i) n := by
  unfold sumIdx
  rw [List.length_range]
  exact sumTo_congr _ fun i hi => by rw [List.getElem?_range hi]

theorem sumIdx_getD {α : Type} (l : List α) (d : α) (f : Nat → α → F) :
    sumIdx l f = sumTo (fun i => f i (l.getD i d)) l.length :=
  sumTo_congr _ fun i hi => by
    rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

theorem runSum_eq_stridedSide (rb ρ : List F) (pos width : Nat) :
    runSum rb ρ pos width = stridedSide [] rb ρ pos 0 1 width := by
  unfold runSum stridedSide
  show _ = add zero _
  rw [zero_add]
  exact sumTo_congr _ fun b _ => by simp only [eqVec, one_mul, Nat.zero_mul, Nat.add_zero]

theorem runSum_nil_one (ρ : List F) (p : Nat) : runSum [] ρ p 1 = eqVec ρ p := by
  show add zero (mul one (eqVec ρ (p + 0))) = eqVec ρ p
  rw [zero_add, one_mul, Nat.add_zero]

/-- A strided side is the sum over its runs. -/
theorem stridedSide_eq_runs (rk rb ρ : List F) (start stride count width : Nat) :
    stridedSide rk rb ρ start stride count width =
      sumTo (fun k => mul (eqVec rk k) (runSum rb ρ (start + k * stride) width)) count := by
  unfold stridedSide runSum
  exact sumTo_congr _ fun k _ => by
    rw [← sumTo_mul_left]
    exact sumTo_congr _ fun b _ => by rw [mul_assoc]

end SumLemmas

/-! ## One constraint, one block -/

section Blocks

variable {F : Type} [LawfulCommRing F]

/-- The value at a point-evaluation `g` of a constraint's weight: `g p + g q` or `g p`. -/
def cval (g : Nat → F) : Constraint F → F
  | .equal p q => add (g p) (g q)
  | .fixed p _ => g p

/-- The constant of a constraint (zero for a copy). -/
def ctgt : Constraint F → F
  | .equal _ _ => zero
  | .fixed _ v => v

theorem sum_ite_point (w : F) (g : Nat → F) (p N : Nat) (hp : p < N) :
    sumTo (fun x => mul (if x = p then w else zero) (g x)) N = mul w (g p) := by
  rw [wb_sumTo_single _ p N hp (fun i _ hne => by simp [hne, zero_mul])]
  simp

theorem sum_constraintWeight (h2 : Char2 F) (w : F) (g : Nat → F) (N : Nat) (c : Constraint F)
    (hc : c.InBounds N) :
    sumTo (fun x => mul (constraintWeight w x c) (g x)) N = mul w (cval g c) := by
  cases c with
  | equal p q =>
    obtain ⟨hp, hq⟩ := hc
    simp only [constraintWeight, cval, sub_char2 h2, right_distrib]
    rw [sumTo_add, sum_ite_point w g p N hp, sum_ite_point w g q N hq, left_distrib]
  | fixed p v =>
    simp only [constraintWeight, cval]
    exact sum_ite_point w g p N hc

/-- `Σ_x W_r(x) g(x) = Σ_i eq(r, i) · cval g (cs[i])` for a list whose positions are below `N`. -/
theorem sum_wiringWeight (h2 : Char2 F) (cs : List (Constraint F)) (r : List F) (g : Nat → F)
    (N : Nat) (hb : ∀ c ∈ cs, c.InBounds N) :
    sumTo (fun x => mul (wiringWeight cs r x) (g x)) N =
      sumIdx cs (fun i c => mul (eqTab r i) (cval g c)) := by
  unfold wiringWeight sumIdx
  simp only [← sumTo_mul_right_local]
  rw [sumTo_comm_local]
  apply sumTo_congr
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  exact sum_constraintWeight h2 _ g N _ (hb _ (List.getElem_mem hi))

/-- `eq(r, base + 2^bv k + b) = hiScale · eq(rk, k) · eq(rb, b)` at an aligned base. -/
theorem eqVec_block (r : List F) (bv kv base k b : Nat) (hr : bv + kv ≤ r.length)
    (halign : 2 ^ (bv + kv) ∣ base) (hk : k < 2 ^ kv) (hb : b < 2 ^ bv) :
    eqVec r (base + (b + 2 ^ bv * k)) =
      mul (eqVec (r.drop (bv + kv)) (base / 2 ^ (bv + kv)))
        (mul (eqVec ((r.drop bv).take kv) k) (eqVec (r.take bv) b)) := by
  obtain ⟨q, rfl⟩ := halign
  have hidx : 2 ^ (bv + kv) * q + (b + 2 ^ bv * k) = b + 2 ^ bv * (k + 2 ^ kv * q) := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc]; omega
  have hq : 2 ^ (bv + kv) * q / 2 ^ (bv + kv) = q :=
    Nat.mul_div_cancel_left q (Nat.pow_pos (by decide : 0 < 2))
  rw [hidx, hq]
  have hlb : (r.take bv).length = bv := by simp only [List.length_take]; omega
  have hlk : ((r.drop bv).take kv).length = kv := by
    simp only [List.length_take, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop bv r]
  rw [eqVec_append, hlb]
  have h1 : eqVec (r.take bv) (b + 2 ^ bv * (k + 2 ^ kv * q)) = eqVec (r.take bv) b := by
    have := eqVec_add_pow (r.take bv) b (k + 2 ^ kv * q); rw [hlb] at this; exact this
  have h2 : (b + 2 ^ bv * (k + 2 ^ kv * q)) / 2 ^ bv = k + 2 ^ kv * q := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hb,
      Nat.zero_add]
  rw [h1, h2]
  conv => lhs; rw [← List.take_append_drop kv (r.drop bv)]
  rw [eqVec_append, hlk, List.drop_drop]
  have h3 : eqVec ((r.drop bv).take kv) (k + 2 ^ kv * q) = eqVec ((r.drop bv).take kv) k := by
    have := eqVec_add_pow ((r.drop bv).take kv) k q; rw [hlk] at this; exact this
  have h4 : (k + 2 ^ kv * q) / 2 ^ kv = q := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hk,
      Nat.zero_add]
  rw [h3, h4, mul_comm (eqVec (r.take bv) b), mul_comm (eqVec ((r.drop bv).take kv) k), mul_assoc]

/-- A placed block's part of `Σ_i eq(r, i) val(cs[i])`, for any `val` that vanishes on
`.equal 0 0`: `hiScale` times the sum over its instances and their bits. -/
theorem block_sum (val : Constraint F → F) (hval : val (.equal 0 0) = zero) (W : Wiring)
    (P : Placed) (r : List F) (hvars : P.vars ≤ r.length) (halign : 2 ^ P.vars ∣ P.base)
    (hlen : (W.runs P.kind).length ≤ 2 ^ P.kVars)
    (hwidth : ∀ u ∈ W.runs P.kind, u.width ≤ 2 ^ P.bVars) :
    sumTo (fun y => mul (eqVec r (P.base + y)) (val (W.localAt P y))) (2 ^ P.vars) =
      mul (P.hiScale r) (sumIdx (W.runs P.kind) fun k u =>
        mul (eqVec (P.rk r) k) (sumTo (fun b => mul (eqVec (P.rb r) b) (val (u.at b))) u.width)) := by
  have hv : P.vars = P.bVars + P.kVars := rfl
  have hpos : ∀ n, 0 < 2 ^ n := fun n => Nat.pow_pos (by decide : 0 < 2)
  -- the summand at instance `k`, bit `b`
  have hterm : ∀ k, k < 2 ^ P.kVars → ∀ b, b < 2 ^ P.bVars →
      mul (eqVec r (P.base + (b + 2 ^ P.bVars * k))) (val (W.localAt P (b + 2 ^ P.bVars * k))) =
        mul (P.hiScale r) (mul (eqVec (P.rk r) k) (mul (eqVec (P.rb r) b)
          (val (match (W.runs P.kind)[k]? with | some u => u.at b | none => .equal 0 0)))) := by
    intro k hk b hb
    rw [eqVec_block r P.bVars P.kVars P.base k b (hv ▸ hvars) (hv ▸ halign) hk hb]
    have hd : (b + 2 ^ P.bVars * k) / 2 ^ P.bVars = k := by
      rw [Nat.add_mul_div_left _ _ (hpos _), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hm : (b + 2 ^ P.bVars * k) % 2 ^ P.bVars = b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    unfold Wiring.localAt
    rw [hd, hm]
    simp only [Placed.hiScale, Placed.rk, Placed.rb, hv, mul_assoc]
  rw [hv, Nat.pow_add, sumTo_mul_split]
  rw [sumTo_congr _ (fun k hk => sumTo_congr _ (fun b hb => hterm k hk b hb))]
  simp only [sumTo_mul_left]
  congr 1
  -- the instances past the list and the bits past a run's width weigh nothing
  have hrow : ∀ k, mul (eqVec (P.rk r) k) (sumTo (fun b => mul (eqVec (P.rb r) b)
      (val (match (W.runs P.kind)[k]? with | some u => u.at b | none => .equal 0 0))) (2 ^ P.bVars))
      = match (W.runs P.kind)[k]? with
        | some u => mul (eqVec (P.rk r) k)
            (sumTo (fun b => mul (eqVec (P.rb r) b) (val (u.at b))) u.width)
        | none => zero := by
    intro k
    cases hk : (W.runs P.kind)[k]? with
    | none =>
      dsimp only
      rw [sumTo_eq_zero _ (fun b _ => by rw [hval, mul_zero]), mul_zero]
    | some u =>
      dsimp only
      have hw := hwidth u (List.mem_of_getElem? hk)
      obtain ⟨e, he⟩ : ∃ e, 2 ^ P.bVars = u.width + e := ⟨2 ^ P.bVars - u.width, by omega⟩
      rw [he, sumTo_extend u.width (fun b hb => by
        simp only [Run.at, ite_eq_right (Nat.not_lt.mpr hb), hval, mul_zero]) e]
  rw [sumTo_congr _ (fun k _ => hrow k)]
  unfold sumIdx
  obtain ⟨e, he⟩ : ∃ e, 2 ^ P.kVars = (W.runs P.kind).length + e :=
    ⟨2 ^ P.kVars - (W.runs P.kind).length, by omega⟩
  rw [he, sumTo_extend (W.runs P.kind).length ?hz e]
  · exact sumTo_congr _ fun k _ => by cases (W.runs P.kind)[k]? <;> rfl
  · intro k hk
    simp only [List.getElem?_eq_none hk]

end Blocks

/-! ## The placement -/

section Placement

theorem layoutFrom_mem : ∀ (its : List Item) (c : Nat) (P : Placed), P ∈ layoutFrom c its →
    ∃ it ∈ its, P.kind = it.kind ∧ P.bVars = it.bVars ∧ P.kVars = it.kVars ∧ c ≤ P.base ∧
      P.base + 2 ^ P.vars ≤ c + sizeSum its
  | [], _, _, h => by simp [layoutFrom] at h
  | it :: rest, c, P, h => by
    simp only [layoutFrom, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨it, List.mem_cons.mpr (Or.inl rfl), rfl, rfl, rfl, Nat.le_refl _, ?_⟩
      show c + 2 ^ (it.bVars + it.kVars) ≤ c + (2 ^ (it.bVars + it.kVars) + sizeSum rest)
      omega
    · obtain ⟨it', hit', h1, h2, h3, h4, h5⟩ := layoutFrom_mem rest (c + 2 ^ it.vars) P h
      refine ⟨it', List.mem_cons.mpr (Or.inr hit'), h1, h2, h3,
        Nat.le_trans (Nat.le_add_right c _) h4, ?_⟩
      simp only [sizeSum]
      rw [← Nat.add_assoc]; exact h5

theorem mem_layoutFrom : ∀ (its : List Item) (c : Nat), ∀ it ∈ its,
    ∃ P ∈ layoutFrom c its, P.kind = it.kind
  | [], _, _, h => by simp at h
  | it :: rest, c, it', h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons.mpr (Or.inl rfl), rfl⟩
    · obtain ⟨P, hP, hk⟩ := mem_layoutFrom rest (c + 2 ^ it.vars) it' h
      exact ⟨P, List.mem_cons.mpr (Or.inr hP), hk⟩

theorem layoutFrom_aligned : ∀ (its : List Item) (c : Nat),
    its.Pairwise (fun a b => b.vars ≤ a.vars) → (∀ it ∈ its, 2 ^ it.vars ∣ c) →
    ∀ P ∈ layoutFrom c its, 2 ^ P.vars ∣ P.base
  | [], _, _, _, P, h => by simp [layoutFrom] at h
  | it :: rest, c, hp, hc, P, h => by
    simp only [layoutFrom, List.mem_cons] at h
    rw [List.pairwise_cons] at hp
    rcases h with rfl | h
    · exact hc it (List.mem_cons.mpr (Or.inl rfl))
    · refine layoutFrom_aligned rest (c + 2 ^ it.vars) hp.2 (fun it' hit' => ?_) P h
      exact Nat.dvd_add (hc it' (List.mem_cons.mpr (Or.inr hit')))
        (Nat.pow_dvd_pow 2 (hp.1 it' hit'))

theorem length_blockList {F : Type} [LawfulCommRing F] (W : Wiring) (P : Placed) :
    (W.blockList (F := F) P).length = 2 ^ P.vars := by
  simp [Wiring.blockList]

theorem length_flatMap_layout {F : Type} [LawfulCommRing F] (W : Wiring) :
    ∀ (its : List Item) (c : Nat),
      ((layoutFrom c its).flatMap (W.blockList (F := F))).length = sizeSum its
  | [], _ => rfl
  | it :: rest, c => by
    simp only [layoutFrom, List.flatMap_cons, List.length_append, length_blockList, sizeSum,
      length_flatMap_layout W rest]
    rfl

/-- The sum over the expanded blocks is the sum of the block sums. -/
theorem sumIdx_layout {F : Type} [LawfulCommRing F] (W : Wiring) (φ : Nat → Constraint F → F) :
    ∀ (its : List Item) (c : Nat),
      sumIdx ((layoutFrom c its).flatMap W.blockList) (fun i a => φ (c + i) a) =
        sumList ((layoutFrom c its).map fun P =>
          sumTo (fun y => φ (P.base + y) (W.localAt P y)) (2 ^ P.vars))
  | [], _ => rfl
  | it :: rest, c => by
    simp only [layoutFrom, List.flatMap_cons, List.map_cons, sumList]
    rw [sumIdx_append]
    congr 1
    · unfold Wiring.blockList
      rw [sumIdx_map, sumIdx_range]
    · rw [← sumIdx_layout W φ rest (c + 2 ^ it.vars)]
      apply sumIdx_congr
      intro i a _
      rw [length_blockList, Nat.add_assoc]
      rfl

/-- Facts of a placement item: its instances fit its instance variables, its runs fit its bit
variables, and the bit-level kinds have no bit variables. -/
def Wiring.Fits (W : Wiring) (it : Item) : Prop :=
  (W.runs it.kind).length ≤ 2 ^ it.kVars ∧ (∀ u ∈ W.runs it.kind, u.width ≤ 2 ^ it.bVars) ∧
    (it.kind.bitLevel = true → it.bVars = 0)

theorem forall_mem_opt (b : Bool) (x : Item) (p : Item → Prop) :
    (∀ y ∈ opt b x, p y) ↔ (b = false → p x) := by
  unfold opt; cases b <;> simp

theorem forall_mem_pick {α : Type} (l : List α) (c : Nat → α → Prop) [∀ i a, Decidable (c i a)]
    (x : Nat → α → Item) (p : Item → Prop) :
    (∀ y ∈ pick l (fun i a => if c i a then some (x i a) else none), p y) ↔
      ∀ i a, l[i]? = some a → c i a → p (x i a) := by
  simp only [pick, List.mem_filterMap, List.mem_range]
  constructor
  · intro h i a ha hc
    have hi : i < l.length := (List.getElem?_eq_some_iff.mp ha).1
    exact h _ ⟨i, hi, by simp [ha, hc]⟩
  · rintro h y ⟨i, _, hy⟩
    cases ha : l[i]? with
    | none => simp [ha] at hy
    | some a =>
      by_cases hc : c i a
      · simp only [ha, hc, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact h i a ha hc
      · simp [ha, hc] at hy

/-- A property of every compact item, list by list. -/
theorem forall_mem_items (W : Wiring) (p : Item → Prop) :
    (∀ it ∈ W.items, p it) ↔
      (W.equal.isEmpty = false → p ⟨.legacyEqual, 0, ceilLog2 W.equal.length⟩) ∧
      (W.fixed.isEmpty = false → p ⟨.legacyFixed, 0, ceilLog2 W.fixed.length⟩) ∧
      (W.wordCopies.isEmpty = false → p ⟨.wordCopies, 6, ceilLog2 W.wordCopies.length⟩) ∧
      (W.fixedWords.isEmpty = false → p ⟨.fixedWords, 6, ceilLog2 W.fixedWords.length⟩) ∧
      (W.subwordCopies.isEmpty = false → p ⟨.subwordCopies, 6, ceilLog2 W.subwordCopies.length⟩) ∧
      (W.subwordFixed.isEmpty = false → p ⟨.subwordFixed, 6, ceilLog2 W.subwordFixed.length⟩) ∧
      (∀ i s, W.stridedCopies[i]? = some s → 0 < s.count ∧ 0 < s.width →
        p ⟨.stridedCopy i, ceilLog2 s.width, ceilLog2 s.count⟩) ∧
      (∀ i s, W.stridedZeros[i]? = some s → 0 < s.count ∧ 0 < s.width →
        p ⟨.stridedZero i, ceilLog2 s.width, ceilLog2 s.count⟩) ∧
      (∀ i s, W.slices[i]? = some s → s.values ≠ [] →
        p ⟨.slice i, 6, ceilLog2 s.values.length⟩) ∧
      (∀ i f, W.families[i]? = some f → 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w →
        p ⟨.family i, 6, f.pv + f.iv⟩) := by
  simp only [Wiring.items, List.forall_mem_append, forall_mem_opt]
  rw [forall_mem_pick W.stridedCopies, forall_mem_pick W.stridedZeros, forall_mem_pick W.slices,
    forall_mem_pick W.families]

theorem items_fits (W : Wiring) (hok : W.ok) : ∀ it ∈ W.items, W.Fits it := by
  obtain ⟨_, _, _, _, _, hsc, hsf, -, -, -, hfm, -⟩ := hok
  rw [forall_mem_items]
  have h64 : (64 : Nat) ≤ 2 ^ 6 := by decide
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun i s hs _ => ?_, fun i s hs _ => ?_, fun i s hs _ => ?_, fun i f hf _ => ?_⟩
  · refine ⟨?_, ?_, fun _ => rfl⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, _, rfl⟩ := hu; simp [copyRun]
  · refine ⟨?_, ?_, fun _ => rfl⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, _, rfl⟩ := hu; simp [constRun]
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, _, rfl⟩ := hu; exact h64
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, _, rfl⟩ := hu; exact h64
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu; exact Nat.le_trans (hsc e he).2.1 h64
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, List.length_map]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      exact Nat.le_trans (hsf e he).2.1 h64
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, hs, List.length_map, List.length_range]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, hs, List.mem_map] at hu
      obtain ⟨k, _, rfl⟩ := hu; exact le_pow_ceilLog2 _
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, hs, List.length_map, List.length_range]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, hs, List.mem_map] at hu
      obtain ⟨k, _, rfl⟩ := hu; exact le_pow_ceilLog2 _
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, hs, List.length_map, List.length_range]; exact le_pow_ceilLog2 _
    · intro u hu; simp only [Wiring.runs, hs, List.mem_map] at hu
      obtain ⟨k, _, rfl⟩ := hu; exact h64
  · refine ⟨?_, ?_, fun h => nomatch h⟩
    · simp only [Wiring.runs, hf, List.length_map, List.length_range]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (le_pow_ceilLog2 _)
    · intro u hu; simp only [Wiring.runs, hf, List.mem_map] at hu
      obtain ⟨k, _, rfl⟩ := hu
      have hw := (hfm f (List.mem_of_getElem? hf)).2.2.2.1
      unfold Fam.recRun
      split
      · exact Nat.le_trans hw h64
      · exact Nat.zero_le _

/-- The plan is sorted by variables descending, takes at most `2 ^ μ` indices, and every item
fits. -/
theorem plan_facts (W : Wiring) (hok : W.ok) :
    W.plan.Pairwise (fun a b => b.vars ≤ a.vars) ∧ sizeSum W.plan ≤ 2 ^ W.mu ∧
      ∀ it ∈ W.plan, W.Fits it := by
  unfold Wiring.mu Wiring.plan
  by_cases hl : W.legacyFlat = true
  · simp only [hl, ↓reduceIte]
    refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
    · show 2 ^ (0 + _) + 0 ≤ _
      rw [Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _
    · intro it hit
      rw [List.mem_singleton] at hit
      subst hit
      refine ⟨?_, ?_, fun _ => rfl⟩
      · simp only [Wiring.runs, List.length_append, List.length_map]; exact le_pow_ceilLog2 _
      · intro u hu
        simp only [Wiring.runs, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ <;> simp [copyRun, constRun]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · have := List.pairwise_mergeSort (le := fun a b : Item => decide (b.vars ≤ a.vars))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) W.items
      exact this.imp (fun h => of_decide_eq_true h)
    · exact Nat.le_trans (Nat.le_max_left _ 1) (le_pow_ceilLog2 _)
    · intro it hit
      exact items_fits W hok it ((List.mergeSort_perm _ _).mem_iff.mp hit)

/-- Every placed block sits in `[0, 2 ^ μ)`, aligned, with the facts of its item. -/
theorem place_facts (W : Wiring) (hok : W.ok) :
    ∀ P ∈ W.place.1, P.base + 2 ^ P.vars ≤ 2 ^ W.place.2 ∧ 2 ^ P.vars ∣ P.base ∧
      (W.runs P.kind).length ≤ 2 ^ P.kVars ∧ (∀ u ∈ W.runs P.kind, u.width ≤ 2 ^ P.bVars) ∧
      (P.kind.bitLevel = true → P.bVars = 0) := by
  intro P hP
  obtain ⟨hpw, hsize, hfits⟩ := plan_facts W hok
  obtain ⟨it, hit, hk, hb, hkv, _, hend⟩ := layoutFrom_mem W.plan 0 P hP
  obtain ⟨f1, f2, f3⟩ := hfits it hit
  refine ⟨Nat.le_trans (by omega) hsize,
    layoutFrom_aligned W.plan 0 hpw (fun _ _ => Nat.dvd_zero _) P hP, ?_, ?_, ?_⟩
  · rw [hk, hkv]; exact f1
  · rw [hk, hb]; exact f2
  · rw [hk, hb]; exact f3

theorem vars_le_mu (W : Wiring) (hok : W.ok) : ∀ P ∈ W.place.1, P.vars ≤ W.place.2 := by
  intro P hP
  have h := (place_facts W hok P hP).1
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

theorem sizeSum_le (W : Wiring) (hok : W.ok) : sizeSum W.plan ≤ 2 ^ W.place.2 :=
  (plan_facts W hok).2.1

theorem length_constraints {F : Type} [LawfulCommRing F] (W : Wiring) (hok : W.ok) :
    (W.constraints (F := F)).length = 2 ^ W.place.2 := by
  have h := sizeSum_le W hok
  unfold Wiring.constraints
  rw [List.length_append, List.length_replicate]
  show ((layoutFrom 0 W.plan).flatMap (W.blockList (F := F))).length + _ = _
  rw [length_flatMap_layout]
  omega

end Placement

/-! ## The block sums are the expanded list's -/

section Main

variable {F : Type} [LawfulCommRing F]

/-- `Σ_i eq(r, i) val(cs[i])` over the expanded list, block by block. -/
theorem constraints_sum (val : Constraint F → F) (hval : val (.equal 0 0) = zero) (W : Wiring)
    (hok : W.ok) (r : List F) (hr : r.length = W.place.2) :
    sumIdx W.constraints (fun i c => mul (eqVec r i) (val c)) =
      sumList (W.place.1.map fun P => mul (P.hiScale r) (sumIdx (W.runs P.kind) fun k u =>
        mul (eqVec (P.rk r) k) (sumTo (fun b => mul (eqVec (P.rb r) b) (val (u.at b))) u.width))) := by
  unfold Wiring.constraints
  rw [sumIdx_append, sumIdx_eq_zero (List.replicate _ _) _ (fun i a h => by
      rw [(List.mem_replicate.mp (List.mem_of_getElem? h)).2, hval, mul_zero]), add_zero]
  have hl := sumIdx_layout W (fun i c => mul (eqVec r i) (val c)) W.plan 0
  simp only [Nat.zero_add] at hl
  show sumIdx ((layoutFrom 0 W.plan).flatMap W.blockList) _ = _
  rw [hl]
  apply sumList_map_congr
  intro P hP
  obtain ⟨_, halign, hlen, hwidth, _⟩ := place_facts W hok P hP
  exact block_sum val hval W P r (hr ▸ vars_le_mu W hok P hP) halign hlen hwidth

/-- Every expanded constraint names positions of the table. -/
theorem constraints_inBounds (W : Wiring) (hok : W.ok) :
    ∀ c ∈ W.constraints (F := F), c.InBounds (2 ^ W.bitVars) := by
  have hpos : 0 < 2 ^ W.bitVars := Nat.pow_pos (by decide : 0 < 2)
  -- every run of every kind lies in the table
  have hruns : ∀ K, ∀ u ∈ W.runs K, ∀ b, b < u.width →
      u.pos + b < 2 ^ W.bitVars ∧ ∀ d, u.dst = some d → d + b < 2 ^ W.bitVars := by
    obtain ⟨h6, heq, hfx, hwc, hfw, hsc, hsf, hstc, hstz, hsl, hfm, -⟩ := hok
    have hwords : 2 ^ W.bitVars = 2 ^ (W.bitVars - 6) * 64 := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, Nat.sub_add_cancel h6]
    intro K u hu b hb
    cases K with
    | flat =>
      simp only [Wiring.runs, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · simp only [copyRun] at hb ⊢
        have := heq e he
        exact ⟨by omega, fun d hd => by cases hd; omega⟩
      · simp only [constRun] at hb ⊢
        have := hfx e he
        exact ⟨by omega, fun d hd => nomatch hd⟩
    | legacyEqual =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [copyRun] at hb ⊢
      have := heq e he
      exact ⟨by omega, fun d hd => by cases hd; omega⟩
    | legacyFixed =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [constRun] at hb ⊢
      have := hfx e he
      exact ⟨by omega, fun d hd => nomatch hd⟩
    | wordCopies =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [copyRun] at hb ⊢
      have := hwc e he
      exact ⟨by omega, fun d hd => by cases hd; omega⟩
    | fixedWords =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [constRun] at hb ⊢
      have := hfw e he
      exact ⟨by omega, fun d hd => nomatch hd⟩
    | subwordCopies =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [copyRun] at hb ⊢
      have := hsc e he
      exact ⟨by omega, fun d hd => by cases hd; omega⟩
    | subwordFixed =>
      simp only [Wiring.runs, List.mem_map] at hu
      obtain ⟨e, he, rfl⟩ := hu
      simp only [constRun] at hb ⊢
      have := hsf e he
      exact ⟨by omega, fun d hd => nomatch hd⟩
    | stridedCopy i =>
      simp only [Wiring.runs] at hu
      cases hs : W.stridedCopies[i]? with
      | none => rw [hs] at hu; simp at hu
      | some s =>
        rw [hs] at hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        simp only [copyRun] at hb ⊢
        have hk' : k ≤ s.count - 1 := by omega
        have h1 := Nat.mul_le_mul_right s.srcStride hk'
        have h2 := Nat.mul_le_mul_right s.dstStride hk'
        rcases hstc s (List.mem_of_getElem? hs) with h | h | ⟨h3, h4⟩
        · omega
        · omega
        · exact ⟨by omega, fun d hd => by cases hd; omega⟩
    | stridedZero i =>
      simp only [Wiring.runs] at hu
      cases hs : W.stridedZeros[i]? with
      | none => rw [hs] at hu; simp at hu
      | some s =>
        rw [hs] at hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        simp only [constRun] at hb ⊢
        have hk' : k ≤ s.count - 1 := by omega
        have h1 := Nat.mul_le_mul_right s.stride hk'
        rcases hstz s (List.mem_of_getElem? hs) with h | h | h3
        · omega
        · omega
        · exact ⟨by omega, fun d hd => nomatch hd⟩
    | slice i =>
      simp only [Wiring.runs] at hu
      cases hs : W.slices[i]? with
      | none => rw [hs] at hu; simp at hu
      | some s =>
        rw [hs] at hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        simp only [constRun] at hb ⊢
        obtain ⟨_, hlast, _⟩ := hsl s (List.mem_of_getElem? hs)
        have hk' : k ≤ s.values.length - 1 := by omega
        have h1 := Nat.mul_le_mul_right s.strideWords hk'
        have hne : s.values ≠ [] := fun h => by simp [h] at hk
        have h3 : (s.values.length - 1) * s.strideWords + s.start / 64 < 2 ^ (W.bitVars - 6) := by
          rcases hlast with h | h
          · exact absurd h hne
          · exact h
        have h4 : k * (s.strideWords * 64) = k * s.strideWords * 64 := by rw [Nat.mul_assoc]
        exact ⟨by omega, fun d hd => nomatch hd⟩
    | family i =>
      simp only [Wiring.runs] at hu
      cases hs : W.families[i]? with
      | none => rw [hs] at hu; simp at hu
      | some f =>
        rw [hs] at hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        obtain ⟨-, -, -, -, -, -, -, hsrc, hdst⟩ := hfm f (List.mem_of_getElem? hs)
        unfold Fam.recRun at hb ⊢
        by_cases hp : k % 2 ^ f.pv < f.ports.length
        · rw [ite_eq_left_of' hp] at hb ⊢
          simp only [copyRun] at hb ⊢
          have hpos : 0 < 2 ^ f.pv := Nat.two_pow_pos _
          have hi : k / 2 ^ f.pv < f.n := by
            rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact hk
          have hs1 : f.src (k / 2 ^ f.pv) (k % 2 ^ f.pv) ≤ f.src (f.n - 1) (k % 2 ^ f.pv) := by
            unfold Fam.src
            exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (by omega)) _)
          have hd1 : f.dst (k / 2 ^ f.pv) (k % 2 ^ f.pv) ≤ f.dst (f.n - 1) (f.ports.length - 1) := by
            unfold Fam.dst
            exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (by omega)) _) (by omega))
          have := hsrc _ hp
          exact ⟨by omega, fun d hd => by cases hd; omega⟩
        · rw [ite_eq_right_of_not' hp] at hb
          simp only [noRun] at hb; omega
  intro c hc
  unfold Wiring.constraints at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨P, _, hc⟩ := List.mem_flatMap.mp hc
    simp only [Wiring.blockList, List.mem_map] at hc
    obtain ⟨y, _, rfl⟩ := hc
    unfold Wiring.localAt
    cases hu : (W.runs P.kind)[y / 2 ^ P.bVars]? with
    | none => exact ⟨hpos, hpos⟩
    | some u =>
      dsimp only
      unfold Run.at
      split
      · rename_i hb
        have := hruns P.kind u (List.mem_of_getElem? hu) _ hb
        cases hd : u.dst with
        | none => exact this.1
        | some d => exact ⟨this.1, this.2 d hd⟩
      · exact ⟨hpos, hpos⟩
  · rw [(List.mem_replicate.mp hc).2]
    exact ⟨hpos, hpos⟩

/-- A run's weight at `ρ`: both runs of a copy, the one run of a constant. -/
def runVal (rb ρ : List F) (u : Run) : F :=
  match u.dst with
  | some d => add (runSum rb ρ u.pos u.width) (runSum rb ρ d u.width)
  | none => runSum rb ρ u.pos u.width

/-- A run's share of the target: the weights of its set bits, for a constant. -/
def runTarget (rb : List F) (u : Run) : F :=
  match u.dst with
  | some _ => zero
  | none => bitsSum rb u.value u.width

theorem run_cval (rb ρ : List F) (u : Run) :
    sumTo (fun b => mul (eqVec rb b) (cval (eqVec ρ) (u.at b))) u.width = runVal rb ρ u := by
  obtain ⟨pos, dst, width, value⟩ := u
  cases dst with
  | some d =>
    show _ = add (runSum rb ρ pos width) (runSum rb ρ d width)
    unfold runSum
    rw [← sumTo_add]
    exact sumTo_congr _ fun b hb => by
      simp only [Run.at, ite_eq_left hb, cval, left_distrib]
  | none =>
    exact sumTo_congr _ fun b hb => by simp only [Run.at, ite_eq_left hb, cval]

theorem run_ctgt (rb : List F) (u : Run) :
    sumTo (fun b => mul (eqVec rb b) (ctgt (u.at b))) u.width = runTarget rb u := by
  obtain ⟨pos, dst, width, value⟩ := u
  cases dst with
  | some d =>
    exact sumTo_eq_zero _ fun b hb => by simp only [Run.at, ite_eq_left hb, ctgt, mul_zero]
  | none =>
    exact sumTo_congr _ fun b hb => by
      simp only [Run.at, ite_eq_left hb, ctgt, bitVal]
      split <;> simp [mul_one, mul_zero]

theorem bitVal_testBit_ite (c : Bool) : Nat.testBit (if c then 1 else 0) 0 = c := by
  cases c <;> rfl

/-- Each kind's sum is the sum over its runs. -/
theorem contrib_runs (W : Wiring) (K : Kind) (rk rb ρ : List F)
    (hrb : K.bitLevel = true → rb = []) :
    W.contrib K rk rb ρ = sumIdx (W.runs K) fun k u => mul (eqVec rk k) (runVal rb ρ u) := by
  cases K with
  | flat =>
    rw [hrb rfl]
    simp only [Wiring.contrib, Wiring.runs]
    rw [sumIdx_append, sumIdx_map, sumIdx_map, List.length_map]
    congr 1
    · exact sumIdx_congr _ _ _ fun i e _ => by simp only [runVal, copyRun, runSum_nil_one]
    · exact sumIdx_congr _ _ _ fun i e _ => by simp only [runVal, constRun, runSum_nil_one]
  | legacyEqual =>
    rw [hrb rfl]
    simp only [Wiring.contrib, Wiring.runs]
    rw [sumIdx_map]
    exact sumIdx_congr _ _ _ fun i e _ => by simp only [runVal, copyRun, runSum_nil_one]
  | legacyFixed =>
    rw [hrb rfl]
    simp only [Wiring.contrib, Wiring.runs]
    rw [sumIdx_map]
    exact sumIdx_congr _ _ _ fun i e _ => by simp only [runVal, constRun, runSum_nil_one]
  | wordCopies =>
    simp only [Wiring.contrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | fixedWords =>
    simp only [Wiring.contrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | subwordCopies =>
    simp only [Wiring.contrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | subwordFixed =>
    simp only [Wiring.contrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | stridedCopy i =>
    simp only [Wiring.contrib, Wiring.runs]
    cases W.stridedCopies[i]? with
    | none => rfl
    | some s =>
      dsimp only
      rw [sumIdx_map, sumIdx_range, stridedSide_eq_runs, stridedSide_eq_runs, ← sumTo_add]
      exact sumTo_congr _ fun k _ => by simp only [runVal, copyRun, left_distrib]
  | stridedZero i =>
    simp only [Wiring.contrib, Wiring.runs]
    cases W.stridedZeros[i]? with
    | none => rfl
    | some s =>
      dsimp only
      rw [sumIdx_map, sumIdx_range, stridedSide_eq_runs]
      rfl
  | slice i =>
    simp only [Wiring.contrib, Wiring.runs]
    cases W.slices[i]? with
    | none => rfl
    | some s =>
      dsimp only
      rw [sumIdx_map, sumIdx_range, stridedSide_eq_runs]
      rfl
  | family i =>
    simp only [Wiring.contrib, Wiring.runs]
    cases W.families[i]? with
    | none => rfl
    | some f =>
      dsimp only
      rw [sumIdx_map, sumIdx_range, sumTo_mul_split]
      apply sumTo_congr
      intro i _
      have hpos : 0 < 2 ^ f.pv := Nat.two_pow_pos _
      have hP : f.ports.length ≤ 2 ^ f.pv := le_pow_ceilLog2 _
      rw [sumTo_le_ext _ f.ports.length (2 ^ f.pv) hP (fun k hk hk' => by
        unfold Fam.recRun
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk', ite_eq_right_of_not' (by omega)]
        show mul _ (add zero zero) = zero
        rw [add_zero, mul_zero])]
      apply sumTo_congr
      intro p hp
      have hm : (p + 2 ^ f.pv * i) % 2 ^ f.pv = p := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hp hP)]
      have hd : (p + 2 ^ f.pv * i) / 2 ^ f.pv = i := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hp hP),
          Nat.zero_add]
      unfold Fam.recRun
      rw [hm, hd, ite_eq_left_of' hp]
      rfl

theorem bitsSum_zero (rb : List F) (w : Nat) : bitsSum rb 0 w = zero :=
  sumTo_eq_zero _ fun b _ => by simp [Nat.zero_testBit]

/-- Each kind's target share is the sum over its runs. -/
theorem targetContrib_runs (W : Wiring) (K : Kind) (rk rb : List F)
    (hrb : K.bitLevel = true → rb = []) :
    W.targetContrib K rk rb = sumIdx (W.runs K) fun k u => mul (eqVec rk k) (runTarget rb u) := by
  have hcopy : ∀ {α : Type} (rb' : List F) (l : List α) (g : α → Run), (∀ a, (g a).dst ≠ none) →
      sumIdx (l.map g) (fun k u => mul (eqVec rk k) (runTarget rb' u)) = zero := by
    intro α rb' l g hg
    rw [sumIdx_map]
    exact sumIdx_eq_zero _ _ fun i a _ => by
      unfold runTarget
      cases hd : (g a).dst with
      | none => exact absurd hd (hg a)
      | some d => exact mul_zero _
  have hfixed : ∀ (k : Nat) (c : Bool),
      mul (eqVec rk k) (runTarget [] (constRun 0 (if c then 1 else 0) 1)) =
        if c then eqVec rk k else zero := by
    intro k c
    show mul (eqVec rk k) (add zero (if Nat.testBit (if c then 1 else 0) 0 then one else zero)) = _
    rw [zero_add, bitVal_testBit_ite]
    cases c <;> simp [mul_one, mul_zero]
  cases K with
  | flat =>
    rw [hrb rfl]
    simp only [Wiring.targetContrib, Wiring.runs]
    rw [sumIdx_append, List.length_map,
      hcopy _ _ _ (fun a => by simp [copyRun]), zero_add, sumIdx_map]
    exact sumIdx_congr _ _ _ fun i e _ => (hfixed _ e.2).symm
  | legacyEqual =>
    simp only [Wiring.targetContrib, Wiring.runs]
    exact (hcopy _ _ _ (fun a => by simp [copyRun])).symm
  | legacyFixed =>
    rw [hrb rfl]
    simp only [Wiring.targetContrib, Wiring.runs]
    rw [sumIdx_map]
    exact sumIdx_congr _ _ _ fun i e _ => (hfixed _ e.2).symm
  | wordCopies =>
    simp only [Wiring.targetContrib, Wiring.runs]
    exact (hcopy _ _ _ (fun a => by simp [copyRun])).symm
  | fixedWords =>
    simp only [Wiring.targetContrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | subwordCopies =>
    simp only [Wiring.targetContrib, Wiring.runs]
    exact (hcopy _ _ _ (fun a => by simp [copyRun])).symm
  | subwordFixed =>
    simp only [Wiring.targetContrib, Wiring.runs]; rw [sumIdx_map]; rfl
  | stridedCopy i =>
    simp only [Wiring.targetContrib, Wiring.runs]
    cases W.stridedCopies[i]? with
    | none => rfl
    | some s => exact (hcopy _ _ _ (fun a => by simp [copyRun])).symm
  | stridedZero i =>
    simp only [Wiring.targetContrib, Wiring.runs]
    cases W.stridedZeros[i]? with
    | none => rfl
    | some s =>
      dsimp only
      rw [sumIdx_map]
      exact (sumIdx_eq_zero _ _ fun i a _ => by
        show mul _ (bitsSum rb 0 s.width) = zero
        rw [bitsSum_zero, mul_zero]).symm
  | slice i =>
    simp only [Wiring.targetContrib, Wiring.runs]
    cases W.slices[i]? with
    | none => rfl
    | some s =>
      dsimp only
      rw [sumIdx_map, sumIdx_range, sumIdx_getD s.values 0]
      rfl
  | family i =>
    simp only [Wiring.targetContrib, Wiring.runs]
    cases W.families[i]? with
    | none => rfl
    | some f => exact (hcopy _ _ _ (fun a => by unfold Fam.recRun; split <;> simp [copyRun, noRun])).symm

theorem wiringTarget_eq_sumIdx (cs : List (Constraint F)) (r : List F) :
    wiringTarget cs r = sumIdx cs (fun i c => constraintTarget (eqTab r i) c) := by
  unfold wiringTarget sumIdx
  exact sumTo_congr _ fun i hi => by simp only [List.getElem?_eq_getElem hi]

/-- **The block sums are the weight polynomial of the expanded list.** For every `r` over the
index space (`hr`: the protocol draws `μ = W.place.2` challenges) and every point `ρ`,
`W.weightAt r ρ = Σ_{x < 2^bitVars} W_r(x) · eq(ρ, x)`, `W_r` the weight table of
`W.constraints` (`Dsig.Spine.Wiring.wiringWeight`). `h2`: the field has characteristic two
(`BinExt`); `hok`: the receiver's `validate_bounds` and `place_compact_blocks`. -/
theorem weightAt_eq (h2 : Char2 F) (W : Wiring) (hok : W.ok) (r ρ : List F)
    (hr : r.length = W.place.2) :
    W.weightAt r ρ =
      sumTo (fun x => mul (wiringWeight W.constraints r x) (eqVec ρ x)) (2 ^ W.bitVars) := by
  rw [sum_wiringWeight h2 _ r _ _ (constraints_inBounds W hok),
    sumIdx_congr _ _ (fun i c => mul (eqVec r i) (cval (eqVec ρ) c))
      (fun i c _ => by rw [eqVec_eq_eqTab h2]),
    constraints_sum (cval (eqVec ρ)) (add_self_char2 h2 _) W hok r hr]
  unfold Wiring.weightAt
  apply sumList_map_congr
  intro P hP
  have hbit := (place_facts W hok P hP).2.2.2.2
  congr 1
  rw [contrib_runs W P.kind (P.rk r) (P.rb r) ρ (fun h => by
    rw [Placed.rb, hbit h, List.take_zero])]
  exact sumIdx_congr _ _ _ fun k u _ => by rw [run_cval]

/-- The same as a multilinear extension: at a point `ρ` of the table's `bitVars` variables
(`hρ`: the block sum-checks end at table points), the block sums are `W_r~(ρ)`. -/
theorem weightAt_eq_mle (h2 : Char2 F) (W : Wiring) (hok : W.ok) (r ρ : List F)
    (hr : r.length = W.place.2) (hρ : ρ.length = W.bitVars) :
    W.weightAt r ρ = mle (wiringWeight W.constraints r) ρ := by
  rw [weightAt_eq h2 W hok r ρ hr, ← sum_eq_mul_eq_mle, hρ]
  exact sumTo_congr _ fun x _ => by rw [mul_comm, eqVec_eq_eqTab h2]

/-- **The target is the expanded list's target.** `W.target r = wiringTarget W.constraints r`
for every `r` of `μ` challenges (`hr`), in characteristic two (`h2`), under `hok`. -/
theorem target_eq (h2 : Char2 F) (W : Wiring) (hok : W.ok) (r : List F)
    (hr : r.length = W.place.2) :
    W.target r = wiringTarget W.constraints r := by
  rw [wiringTarget_eq_sumIdx, sumIdx_congr _ _ (fun i c => mul (eqVec r i) (ctgt c)) (fun i c _ => by
      rw [eqVec_eq_eqTab h2]; cases c <;> simp [constraintTarget, ctgt, mul_zero]),
    constraints_sum ctgt rfl W hok r hr]
  unfold Wiring.target
  apply sumList_map_congr
  intro P hP
  have hbit := (place_facts W hok P hP).2.2.2.2
  congr 1
  rw [targetContrib_runs W P.kind (P.rk r) (P.rb r) (fun h => by
    rw [Placed.rb, hbit h, List.take_zero])]
  exact sumIdx_congr _ _ _ fun k u _ => by rw [run_ctgt]

end Main

/-! ## What the lists say, and what the expanded constraints say -/

section Holds

variable {F : Type} [LawfulCommRing F]

/-- What a run says of a table of bits at its bit `b`. -/
def Run.bitHolds (m : Nat → Bool) (u : Run) (b : Nat) : Prop :=
  match u.dst with
  | some d => m (u.pos + b) = m (d + b)
  | none => m (u.pos + b) = u.value.testBit b

/-- What a run says of a table of bits. -/
def Run.HoldsB (m : Nat → Bool) (u : Run) : Prop := ∀ b, b < u.width → u.bitHolds m b

theorem bitVal_inj (h01 : (one : F) ≠ zero) (a b : Bool) :
    (bitVal a : F) = bitVal b ↔ a = b := by
  cases a <;> cases b <;> simp [bitVal, h01, Ne.symm h01]

theorem at_holds (h01 : (one : F) ≠ zero) (m : Nat → Bool) (u : Run) (b : Nat) (hb : b < u.width) :
    (u.at b : Constraint F).Holds (fun x => bitVal (m x)) ↔ u.bitHolds m b := by
  obtain ⟨pos, dst, width, value⟩ := u
  have hb' : b < width := hb
  cases dst with
  | some d =>
    simp only [Run.at, hb', ↓reduceIte, Constraint.Holds, Run.bitHolds]
    exact bitVal_inj h01 _ _
  | none =>
    simp only [Run.at, hb', ↓reduceIte, Constraint.Holds, Run.bitHolds]
    exact bitVal_inj h01 _ _

/-- The expanded constraints hold exactly when every run of every placed block does. -/
theorem constraints_holds_iff (h01 : (one : F) ≠ zero) (W : Wiring) (hok : W.ok) (m : Nat → Bool) :
    (∀ c ∈ W.constraints (F := F), c.Holds (fun x => bitVal (m x))) ↔
      ∀ P ∈ W.place.1, ∀ u ∈ W.runs P.kind, u.HoldsB m := by
  constructor
  · intro h P hP u hu b hb
    obtain ⟨_, _, hlen, hwidth, _⟩ := place_facts W hok P hP
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hu
    have hklt : k < (W.runs P.kind).length := (List.getElem?_eq_some_iff.mp hk).1
    have hw := hwidth u hu
    have hpos : 0 < 2 ^ P.bVars := Nat.pow_pos (by decide : 0 < 2)
    have hbb : b < 2 ^ P.bVars := by omega
    have hy : b + 2 ^ P.bVars * k < 2 ^ P.vars := by
      have h1 : 2 ^ P.bVars * (k + 1) ≤ 2 ^ P.bVars * 2 ^ P.kVars :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      show _ < 2 ^ (P.bVars + P.kVars)
      rw [Nat.pow_add]
      omega
    have hmem : (u.at b : Constraint F) ∈ W.constraints := by
      unfold Wiring.constraints
      apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨P, hP, ?_⟩
      simp only [Wiring.blockList, List.mem_map, List.mem_range]
      refine ⟨b + 2 ^ P.bVars * k, hy, ?_⟩
      have hd : (b + 2 ^ P.bVars * k) / 2 ^ P.bVars = k := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hbb, Nat.zero_add]
      have hm : (b + 2 ^ P.bVars * k) % 2 ^ P.bVars = b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbb]
      unfold Wiring.localAt
      rw [hd, hm, hk]
    exact (at_holds h01 m u b hb).mp (h _ hmem)
  · intro h c hc
    unfold Wiring.constraints at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨P, hP, hc⟩ := List.mem_flatMap.mp hc
      simp only [Wiring.blockList, List.mem_map] at hc
      obtain ⟨y, _, rfl⟩ := hc
      unfold Wiring.localAt
      cases hu : (W.runs P.kind)[y / 2 ^ P.bVars]? with
      | none => exact rfl
      | some u =>
        by_cases hb : y % 2 ^ P.bVars < u.width
        · exact (at_holds h01 m u _ hb).mpr (h P hP u (List.mem_of_getElem? hu) _ hb)
        · have h0 : (u.at (y % 2 ^ P.bVars) : Constraint F) = .equal 0 0 := by
            unfold Run.at
            exact ite_eq_right hb
          show (u.at (y % 2 ^ P.bVars) : Constraint F).Holds _
          rw [h0]
          exact rfl
    · rw [(List.mem_replicate.mp hc).2]
      exact rfl

theorem testBit_ite_zero (c : Bool) : Nat.testBit (if c then 1 else 0) 0 = c := by
  cases c <;> rfl

/-- The lists' meaning gives every run's. -/
theorem holds_runs (W : Wiring) (m : Nat → Bool) (h : W.Holds m) :
    ∀ K, ∀ u ∈ W.runs K, u.HoldsB m := by
  obtain ⟨heq, hfx, hwc, hfw, hsc, hsf, hstc, hstz, hsl, hfm⟩ := h
  intro K u hu b hb
  cases K with
  | flat =>
    simp only [Wiring.runs, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · have : b = 0 := by simp only [copyRun] at hb; omega
      subst this
      exact heq e he
    · have : b = 0 := by simp only [constRun] at hb; omega
      subst this
      show m e.1 = Nat.testBit (if e.2 then 1 else 0) 0
      rw [testBit_ite_zero]; exact hfx e he
  | legacyEqual =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    have : b = 0 := by simp only [copyRun] at hb; omega
    subst this
    exact heq e he
  | legacyFixed =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    have : b = 0 := by simp only [constRun] at hb; omega
    subst this
    show m e.1 = Nat.testBit (if e.2 then 1 else 0) 0
    rw [testBit_ite_zero]; exact hfx e he
  | wordCopies =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact hwc e he b hb
  | fixedWords =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact hfw e he b hb
  | subwordCopies =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact hsc e he b hb
  | subwordFixed =>
    simp only [Wiring.runs, List.mem_map] at hu
    obtain ⟨e, he, rfl⟩ := hu
    exact hsf e he b hb
  | stridedCopy i =>
    simp only [Wiring.runs] at hu
    cases hs : W.stridedCopies[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      exact hstc s (List.mem_of_getElem? hs) k hk b hb
  | stridedZero i =>
    simp only [Wiring.runs] at hu
    cases hs : W.stridedZeros[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      show m (s.start + k * s.stride + b) = Nat.testBit 0 b
      rw [Nat.zero_testBit]
      exact hstz s (List.mem_of_getElem? hs) k hk b hb
  | slice i =>
    simp only [Wiring.runs] at hu
    cases hs : W.slices[i]? with
    | none => rw [hs] at hu; simp at hu
    | some s =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      show m (s.start / 64 * 64 + k * (s.strideWords * 64) + b) = (s.values.getD k 0).testBit b
      have hpos : (s.start / 64 + k * s.strideWords) * 64 = s.start / 64 * 64 + k * (s.strideWords * 64) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [← hpos]
      exact hsl s (List.mem_of_getElem? hs) k hk b hb
  | family i =>
    simp only [Wiring.runs] at hu
    cases hs : W.families[i]? with
    | none => rw [hs] at hu; simp at hu
    | some f =>
      rw [hs] at hu
      simp only [List.mem_map, List.mem_range] at hu
      obtain ⟨k, hk, rfl⟩ := hu
      unfold Fam.recRun at hb ⊢
      by_cases hp : k % 2 ^ f.pv < f.ports.length
      · rw [ite_eq_left_of' hp] at hb ⊢
        have hpos : 0 < 2 ^ f.pv := Nat.two_pow_pos _
        have hi : k / 2 ^ f.pv < f.n := by
          rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact hk
        exact hfm f (List.mem_of_getElem? hs) _ hi _ hp b hb
      · rw [ite_eq_right_of_not' hp] at hb
        simp only [noRun] at hb; omega

theorem isEmpty_false_of_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) : l.isEmpty = false := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

/-- Every run of every planned block gives the lists' meaning: a list with an entry has a
block in the plan. -/
theorem runs_holds (W : Wiring) (m : Nat → Bool)
    (h : ∀ it ∈ W.plan, ∀ u ∈ W.runs it.kind, u.HoldsB m) : W.Holds m := by
  unfold Wiring.plan at h
  by_cases hl : W.legacyFlat = true
  · simp only [hl, ↓reduceIte, List.mem_singleton, forall_eq] at h
    simp only [Wiring.legacyFlat, Bool.and_eq_true, List.isEmpty_iff] at hl
    obtain ⟨⟨⟨⟨⟨⟨⟨hwc, hfw⟩, hsc⟩, hsf⟩, hstc⟩, hstz⟩, hsl⟩, hfm⟩ := hl
    refine ⟨fun e he => ?_, fun e he => ?_, by simp [hwc], by simp [hfw], by simp [hsc],
      by simp [hsf], by simp [hstc], by simp [hstz], by simp [hsl], by simp [hfm]⟩
    · exact h (copyRun e.1 e.2 1)
        (by simp only [Wiring.runs, List.mem_append, List.mem_map]; exact Or.inl ⟨e, he, rfl⟩)
        0 (by simp [copyRun])
    · have := h (constRun e.1 (if e.2 then 1 else 0) 1)
        (by simp only [Wiring.runs, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩)
        0 (by simp [constRun])
      change m e.1 = Nat.testBit (if e.2 then 1 else 0) 0 at this
      rw [testBit_ite_zero] at this
      exact this
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    have h' : ∀ it ∈ W.items, ∀ u ∈ W.runs it.kind, u.HoldsB m := fun it hit =>
      h it ((List.mergeSort_perm _ _).mem_iff.mpr hit)
    rw [forall_mem_items] at h'
    obtain ⟨heq, hfx, hwc, hfw, hsc, hsf, hstc, hstz, hsl, hfm⟩ := h'
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he b hb => ?_, fun e he b hb => ?_,
      fun e he b hb => ?_, fun e he b hb => ?_, fun s hs k hk b hb => ?_,
      fun s hs k hk b hb => ?_, fun s hs k hk b hb => ?_, fun f hf i hi p hp b hb => ?_⟩
    · exact heq (isEmpty_false_of_mem he) (copyRun e.1 e.2 1)
        (List.mem_map.mpr ⟨e, he, rfl⟩) 0 (by simp [copyRun])
    · have := hfx (isEmpty_false_of_mem he) (constRun e.1 (if e.2 then 1 else 0) 1)
        (List.mem_map.mpr ⟨e, he, rfl⟩) 0 (by simp [constRun])
      change m e.1 = Nat.testBit (if e.2 then 1 else 0) 0 at this
      rw [testBit_ite_zero] at this
      exact this
    · exact hwc (isEmpty_false_of_mem he) _ (List.mem_map.mpr ⟨e, he, rfl⟩) b hb
    · exact hfw (isEmpty_false_of_mem he) _ (List.mem_map.mpr ⟨e, he, rfl⟩) b hb
    · exact hsc (isEmpty_false_of_mem he) _ (List.mem_map.mpr ⟨e, he, rfl⟩) b hb
    · exact hsf (isEmpty_false_of_mem he) _ (List.mem_map.mpr ⟨e, he, rfl⟩) b hb
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      refine hstc i s hi ⟨by omega, by omega⟩
        (copyRun (s.src + k * s.srcStride) (s.dst + k * s.dstStride) s.width) ?_ b hb
      simp only [Wiring.runs, hi]
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      have := hstz i s hi ⟨by omega, by omega⟩ (constRun (s.start + k * s.stride) 0 s.width)
        (by simp only [Wiring.runs, hi]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) b hb
      change m (s.start + k * s.stride + b) = Nat.testBit 0 b at this
      rw [Nat.zero_testBit] at this
      exact this
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
      have hne : s.values ≠ [] := fun h => by simp [h] at hk
      have := hsl i s hi hne
        (constRun (s.start / 64 * 64 + k * (s.strideWords * 64)) (s.values.getD k 0) 64)
        (by simp only [Wiring.runs, hi]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) b hb
      change m (s.start / 64 * 64 + k * (s.strideWords * 64) + b) = (s.values.getD k 0).testBit b at this
      have hpos : (s.start / 64 + k * s.strideWords) * 64 =
          s.start / 64 * 64 + k * (s.strideWords * 64) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [hpos]
      exact this
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
      have hPv : f.ports.length ≤ 2 ^ f.pv := le_pow_ceilLog2 _
      have hP : p < 2 ^ f.pv := Nat.lt_of_lt_of_le hp hPv
      have hpos : 0 < 2 ^ f.pv := Nat.two_pow_pos _
      have hm : (p + 2 ^ f.pv * i) % 2 ^ f.pv = p := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP]
      have hd : (p + 2 ^ f.pv * i) / 2 ^ f.pv = i := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hP, Nat.zero_add]
      have hk : p + 2 ^ f.pv * i < 2 ^ f.pv * f.n := by
        have : 2 ^ f.pv * (i + 1) ≤ 2 ^ f.pv * f.n := Nat.mul_le_mul_left _ hi
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have := hfm j f hj ⟨by omega, fun h => by simp [h] at hp, by omega⟩ (f.recRun (p + 2 ^ f.pv * i))
        (by simp only [Wiring.runs, hj]; exact List.mem_map.mpr ⟨_, List.mem_range.mpr hk, rfl⟩) b
      unfold Fam.recRun at this
      rw [hm, hd, ite_eq_left_of' hp] at this
      exact this hb

/-- **The lists hold of a table exactly when the expanded constraints hold of it.** For a table
of bits `m`, read in the field as `0`/`1` (`h01`: the field's `1 ≠ 0`), under `hok`. -/
theorem holds_iff (h01 : (one : F) ≠ zero) (W : Wiring) (hok : W.ok) (m : Nat → Bool) :
    W.Holds m ↔ ∀ c ∈ W.constraints (F := F), c.Holds (fun x => bitVal (m x)) := by
  rw [constraints_holds_iff h01 W hok m]
  constructor
  · intro h P _ u hu
    exact holds_runs W m h P.kind u hu
  · intro h
    apply runs_holds W m
    intro it hit u hu
    obtain ⟨P, hP, hk⟩ := mem_layoutFrom W.plan 0 it hit
    exact h P hP u (hk ▸ hu)

end Holds

/-! ## The weighting test at the expanded list -/

section Count

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **If the lists fail on a table, the verifier's target meets the true weighted sum at few
points.** For a table of bits `m` on which `W.Holds` fails, the draws `r ∈ S^μ` at which
`Σ_{x < 2^bitVars} W_r(x) m(x)` equals the target the verifier computes (`W.target r`) are at
most `μ · |S|^(μ-1)`: `wiring_zero_test` at `W.constraints` through `wiring_rearrangement`,
`target_eq` and `holds_iff`. `h2`: characteristic two; `hS`: the challenge set has no repeats;
`hok`: the receiver's checks. At every other `r` the block shares that pass the total check
`Σ_B s_B = target` include a false one (`Dsig.Spine.Wiring.wiring_blocks_sound`, given the
layout's cover). -/
theorem sum_eq_target_count (h2 : Char2 F) (S : List F) (hS : S.Nodup) (W : Wiring) (hok : W.ok)
    (m : Nat → Bool) (hfail : ¬ W.Holds m) :
    ((tuples S W.place.2).filter fun r =>
        decide (sumTo (fun x => mul (wiringWeight W.constraints r x) (bitVal (m x)))
          (2 ^ W.bitVars) = W.target r)).length * S.length
      ≤ W.place.2 * S.length ^ W.place.2 := by
  have h01 : (one : F) ≠ zero := fun h => LawfulIntegralDomain.zero_ne_one h.symm
  have hbad : ∃ c ∈ W.constraints (F := F), ¬ c.Holds (fun x => bitVal (m x)) := by
    apply Classical.byContradiction
    intro hno
    apply hfail
    rw [holds_iff h01 W hok m]
    intro c hc
    exact Classical.byContradiction fun hn => hno ⟨c, hc, hn⟩
  have hcount := wiring_zero_test S hS (fun x => bitVal (m x)) W.constraints W.place.2
    (by rw [length_constraints W hok]; exact Nat.le_refl _) hbad
  have hfilter : ((tuples S W.place.2).filter fun r =>
        decide (sumTo (fun x => mul (wiringWeight W.constraints r x) (bitVal (m x)))
          (2 ^ W.bitVars) = W.target r)) =
      (tuples S W.place.2).filter fun r =>
        decide (mle (defects (fun x => bitVal (m x)) W.constraints) r = zero) := by
    apply List.filter_congr
    intro r hr
    have hlen := length_of_mem_tuples S _ r hr
    rw [wiring_rearrangement _ W.constraints r (2 ^ W.bitVars)
        (by rw [length_constraints W hok, hlen]; exact Nat.le_refl _) (constraints_inBounds W hok),
      target_eq h2 W hok r hlen]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h, sub_self], fun h => eq_of_sub_eq_zero h⟩
  rw [hfilter]
  exact hcount

end Count

end Dsig.Verifier.WiringSpec

namespace Dsig.Verifier.WiringSpec

/-! ## Placement examples

Three equal pairs, one word copy and a strided copy of four 64-bit runs: the strided block
(8 variables) first at base 0, the word copies (6) at 256, the pairs (2) at 320; the cursor is
324 and `μ = 9`. Two blocks of equal size keep `BlockKind` order. -/

def exampleKey : Wiring :=
  { bitVars := 12, equal := [(1, 2), (3, 4), (5, 6)], wordCopies := [(1, 2)],
    stridedCopies := [⟨0, 64, 1024, 64, 4, 64⟩] }

#guard (exampleKey.place.1.map fun P => (P.kind, P.base, P.bVars, P.kVars)) ==
    [(.stridedCopy 0, 0, 6, 2), (.wordCopies, 256, 6, 0), (.legacyEqual, 320, 0, 2)]
#guard exampleKey.place.2 == 9
#guard exampleKey.ok

def exampleTie : Wiring := { bitVars := 12, fixedWords := [(3, 7)], wordCopies := [(1, 2)] }

#guard (exampleTie.place.1.map fun P => (P.kind, P.base)) == [(.wordCopies, 0), (.fixedWords, 64)]
#guard exampleTie.place.2 == 7

/-- The legacy mode: one block of `|equal| + |fixed| = 5` instances, `μ = 3`. -/
def exampleFlat : Wiring :=
  { bitVars := 8, equal := [(1, 2), (3, 4)], fixed := [(5, true), (6, false), (7, true)] }

#guard (exampleFlat.place.1.map fun P => (P.kind, P.base, P.bVars, P.kVars)) == [(.flat, 0, 0, 3)]
#guard exampleFlat.place.2 == 3

end Dsig.Verifier.WiringSpec

namespace Dsig.Verifier.WiringSpec

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow sumTo_comm_local
  sumTo_mul_right_local sumTo_ite_lt)

/-! ## The factored forms the Rust evaluates

These are what the compiled `W~` and target are proved against: a word run factors into
`eq(r_<6, ρ_<6)`-style low part times `eq(ρ_≥6, w)` (`eval_weight_at_rho`'s
`eq_r6_rho6 · at_word(w)`), and the constants' targets sum bit-major (`target_words_xor`). -/

section Factored

variable {F : Type} [LawfulCommRing F]

/-- **A word run factors at bit 6.** `Σ_{b<64} eq(rb, b) eq(ρ, 64 w + b) =
(Σ_{b<64} eq(rb, b) eq(ρ_<6, b)) · eq(ρ_≥6, w)` for `ρ` of at least 6 coordinates (the verifier's
point has `bitVars ≥ 6`, `Wiring.ok`). With `rb = r_<6` the first factor is Rust's
`eq_r6_rho6`. -/
theorem runSum_word (rb ρ : List F) (w : Nat) (hρ : 6 ≤ ρ.length) :
    runSum rb ρ (w * 64) 64 =
      mul (sumTo (fun b => mul (eqVec rb b) (eqVec (ρ.take 6) b)) 64) (eqVec (ρ.drop 6) w) := by
  unfold runSum
  rw [← sumTo_mul_right_local]
  apply sumTo_congr
  intro b hb
  have hl : (ρ.take 6).length = 6 := by simp only [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop 6 ρ]
  rw [eqVec_append, hl]
  have h1 : eqVec (ρ.take 6) (w * 64 + b) = eqVec (ρ.take 6) b := by
    have := eqVec_add_pow (ρ.take 6) b w
    rw [hl] at this
    rw [show w * 64 + b = b + 2 ^ 6 * w by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
    exact this
  have h2 : (w * 64 + b) / 2 ^ 6 = w := by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [h1, h2, mul_assoc]

/-- `target_words_xor` over a list of 64-bit constants: `Σ_{b<64} eq(rb, b) · Σ_{k : bit b of
vs[k]} eq(rk, k)`. -/
def wordsXor (rk rb : List F) (vs : List Nat) : F :=
  sumTo (fun b => mul (eqVec rb b) (sumIdx vs fun k v => if v.testBit b then eqVec rk k else zero)) 64

/-- Instance-major and bit-major sums of a list of constants agree. -/
theorem bitMajor (rk rb : List F) (vs : List Nat) (w : Nat) :
    sumIdx vs (fun k v => mul (eqVec rk k) (bitsSum rb v w)) =
      sumTo (fun b => mul (eqVec rb b)
        (sumIdx vs fun k v => if v.testBit b then eqVec rk k else zero)) w := by
  simp only [sumIdx_getD vs 0]
  unfold bitsSum
  simp only [← sumTo_mul_left]
  rw [sumTo_comm_local]
  apply sumTo_congr; intro b _
  apply sumTo_congr; intro k _
  cases (vs.getD k 0).testBit b <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  exact mul_comm _ _

/-- `mask_u64_bits`. -/
def mask (len : Nat) : Nat := if 64 ≤ len then 2 ^ 64 - 1 else 2 ^ len - 1

theorem targetContrib_fixedWords (W : Wiring) (rk rb : List F) :
    W.targetContrib .fixedWords rk rb = wordsXor rk rb (W.fixedWords.map (·.2)) := by
  unfold wordsXor
  rw [← bitMajor, sumIdx_map]
  rfl

theorem targetContrib_slice (W : Wiring) (i : Nat) (rk rb : List F) :
    W.targetContrib (.slice i) rk rb =
      match W.slices[i]? with
      | some s => wordsXor rk rb s.values
      | none => zero := by
  simp only [Wiring.targetContrib]
  cases W.slices[i]? with
  | none => rfl
  | some s => exact bitMajor rk rb s.values 64

/-- The subword constants, masked to their lengths as the Rust masks them, read over all 64 bits:
the same target (`hok`: every length is at most 64). -/
theorem targetContrib_subwordFixed (W : Wiring) (hok : W.ok) (rk rb : List F) :
    W.targetContrib .subwordFixed rk rb =
      wordsXor rk rb (W.subwordFixed.map fun e => e.2.1 &&& mask e.2.2) := by
  unfold wordsXor
  rw [← bitMajor, sumIdx_map]
  simp only [Wiring.targetContrib]
  apply sumIdx_congr
  intro k e he
  have hlen := (hok.2.2.2.2.2.2.1 e (List.mem_of_getElem? he)).2.1
  have hm : mask e.2.2 = 2 ^ e.2.2 - 1 := by
    unfold mask
    split
    · have : e.2.2 = 64 := by omega
      rw [this]
    · rfl
  congr 1
  unfold bitsSum
  rw [← sumTo_ite_lt _ e.2.2 64 hlen]
  apply sumTo_congr
  intro b _
  rw [hm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h1 : b < e.2.2 <;> by_cases h2 : e.2.1.testBit b <;> simp [h1, h2]

end Factored

end Dsig.Verifier.WiringSpec

namespace Dsig.Verifier.WiringSpec

/-! ## The placement order is the Rust's

`place_compact_blocks` sorts its items with
`sort_by(|a, b| b.vars.cmp(&a.vars).then_with(|| a.kind.cmp(&b.kind)))`: variables descending,
ties in `BlockKind` order (its derived `Ord`: variant order, then the index of a strided
descriptor or slice). `Wiring.plan` sorts by variables only, with the stable `List.mergeSort`, over
items listed in `BlockKind` order; `plan_order` shows the result is ordered the Rust's way, and
since no two items share a kind, that order is the Rust's. -/

/-- `BlockKind`'s variant order (`flat`, the legacy mode's only block, first). -/
def Kind.tag : Kind → Nat
  | .flat => 0
  | .legacyEqual => 1
  | .legacyFixed => 2
  | .wordCopies => 3
  | .fixedWords => 4
  | .subwordCopies => 5
  | .subwordFixed => 6
  | .stridedCopy _ => 7
  | .stridedZero _ => 8
  | .slice _ => 9
  | .family _ => 10

def Kind.idx : Kind → Nat
  | .stridedCopy i | .stridedZero i | .slice i | .family i => i
  | _ => 0

/-- `BlockKind`'s derived `<`. -/
def Kind.Lt (a b : Kind) : Prop := a.tag < b.tag ∨ (a.tag = b.tag ∧ a.idx < b.idx)

/-- Two orders of the same two entries cannot both be sublists of a list without repeats. -/
theorem not_both_pairs {α : Type} : ∀ {M : List α} {a b : α}, M.Nodup → List.Sublist [a, b] M →
    List.Sublist [b, a] M → False
  | [], _, _, _, h1, _ => by simp at h1
  | x :: M, a, b, hM, h1, h2 => by
    rw [List.nodup_cons] at hM
    rw [List.sublist_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨r, hr, h1⟩ <;> rcases h2 with h2 | ⟨r', hr', h2⟩
    · exact not_both_pairs hM.2 h1 h2
    · simp only [List.cons.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact hM.1 (h1.subset (by simp))
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact hM.1 (h2.subset (by simp))
    · simp only [List.cons.injEq] at hr hr'
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hb, rfl⟩ := hr'
      exact hM.1 (h1.subset (by simp [hb]))

/-- **Stable sort by one key keeps a list's order among ties.** If `l` is ordered by a strict
relation `Lt`, sorting it by `key` descending with `List.mergeSort` orders it by `key` descending
and then by `Lt`. -/
theorem mergeSort_tiebreak {α : Type} (l : List α) (key : α → Nat) (Lt : α → α → Prop)
    (hl : l.Pairwise Lt) (hirr : ∀ a, ¬ Lt a a) :
    (l.mergeSort fun a b => decide (key b ≤ key a)).Pairwise
      (fun a b => key b < key a ∨ (key b = key a ∧ Lt a b)) := by
  have trans : ∀ a b c : α, decide (key b ≤ key a) = true → decide (key c ≤ key b) = true →
      decide (key c ≤ key a) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  have total : ∀ a b : α, (decide (key b ≤ key a) || decide (key a ≤ key b)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hsorted := List.pairwise_mergeSort trans total l
  have hnodup : l.Nodup := hl.imp fun {a b} (h : Lt a b) (hab : a = b) => hirr a (by
    subst hab; exact h)
  have hMnodup := (List.mergeSort_perm l (fun a b => decide (key b ≤ key a))).nodup_iff.mpr hnodup
  have hpairs : l.Pairwise (fun x y => List.Sublist [x, y] l ∧ Lt x y) :=
    (List.pairwise_of_forall_sublist (fun h => h)).and hl
  apply List.pairwise_of_forall_sublist
  intro a b hab
  have hle : key b ≤ key a := of_decide_eq_true (List.pairwise_iff_forall_sublist.mp hsorted hab)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have ha : a ∈ l := List.mem_mergeSort.mp (hab.subset (by simp))
    have hb : b ∈ l := List.mem_mergeSort.mp (hab.subset (by simp))
    have hne : a ≠ b := by
      have := hMnodup.sublist hab
      simp at this
      exact this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact (List.pairwise_iff_getElem.mp hpairs i j hi hj hij).2
    · exact absurd rfl hne
    · have hp := (List.pairwise_iff_getElem.mp hpairs j i hj hi hij).1
      have hM := List.pair_sublist_mergeSort trans total (by simp only [decide_eq_true_eq]; omega) hp
      exact (not_both_pairs hMnodup hab hM).elim

theorem opt_pairwise (b : Bool) (x : Item) (R : Item → Item → Prop) : (opt b x).Pairwise R := by
  unfold opt; split <;> simp

theorem pick_pairwise {α : Type} (l : List α) (c : Nat → α → Prop) [∀ i a, Decidable (c i a)]
    (x : Nat → α → Item) (R : Item → Item → Prop) (h : ∀ i j a b, i < j → R (x i a) (x j b)) :
    (pick l (fun i a => if c i a then some (x i a) else none)).Pairwise R := by
  unfold pick
  rw [List.pairwise_filterMap]
  refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := l.length))
  intro i j hij y hy y' hy'
  cases hi : l[i]? with
  | none => simp [hi] at hy
  | some a =>
    cases hj : l[j]? with
    | none => simp [hj] at hy'
    | some b =>
      by_cases hca : c i a
      · by_cases hcb : c j b
        · simp only [hi, hca, ↓reduceIte, Option.some.injEq] at hy
          simp only [hj, hcb, ↓reduceIte, Option.some.injEq] at hy'
          subst hy; subst hy'
          exact h i j a b hij
        · simp [hj, hcb] at hy'
      · simp [hi, hca] at hy

/-- The compact items are listed in `BlockKind` order. -/
theorem items_pairwise (W : Wiring) : W.items.Pairwise (fun a b => Kind.Lt a.kind b.kind) := by
  have p1 : (pick W.stridedCopies (fun i s => if 0 < s.count ∧ 0 < s.width then
      some (⟨.stridedCopy i, ceilLog2 s.width, ceilLog2 s.count⟩ : Item) else none)).Pairwise
      (fun a b => Kind.Lt a.kind b.kind) :=
    pick_pairwise _ _ _ _ (fun _ _ _ _ h => Or.inr ⟨rfl, h⟩)
  have p2 : (pick W.stridedZeros (fun i s => if 0 < s.count ∧ 0 < s.width then
      some (⟨.stridedZero i, ceilLog2 s.width, ceilLog2 s.count⟩ : Item) else none)).Pairwise
      (fun a b => Kind.Lt a.kind b.kind) :=
    pick_pairwise _ _ _ _ (fun _ _ _ _ h => Or.inr ⟨rfl, h⟩)
  have p3 : (pick W.slices (fun i s => if s.values ≠ [] then
      some (⟨.slice i, 6, ceilLog2 s.values.length⟩ : Item) else none)).Pairwise
      (fun a b => Kind.Lt a.kind b.kind) :=
    pick_pairwise _ _ _ _ (fun _ _ _ _ h => Or.inr ⟨rfl, h⟩)
  have p4 : (pick W.families (fun i f => if 0 < f.n ∧ f.ports ≠ [] ∧ 0 < f.w then
      some (⟨.family i, 6, f.pv + f.iv⟩ : Item) else none)).Pairwise
      (fun a b => Kind.Lt a.kind b.kind) :=
    pick_pairwise _ _ _ _ (fun _ _ _ _ h => Or.inr ⟨rfl, h⟩)
  unfold Wiring.items
  simp only [List.pairwise_append, opt_pairwise, p1, p2, p3, p4, List.forall_mem_append,
    forall_mem_opt, forall_mem_pick, true_and]
  simp [Kind.Lt, Kind.tag, Kind.idx]

/-- **The plan is in the Rust's order**: variables descending, ties in `BlockKind` order. -/
theorem plan_order (W : Wiring) :
    W.plan.Pairwise (fun a b => b.vars < a.vars ∨ (b.vars = a.vars ∧ Kind.Lt a.kind b.kind)) := by
  unfold Wiring.plan
  split
  · exact List.pairwise_singleton _ _
  · exact mergeSort_tiebreak W.items Item.vars (fun a b => Kind.Lt a.kind b.kind)
      (items_pairwise W) (fun a h => by rcases h with h | ⟨_, h⟩ <;> omega)

end Dsig.Verifier.WiringSpec
