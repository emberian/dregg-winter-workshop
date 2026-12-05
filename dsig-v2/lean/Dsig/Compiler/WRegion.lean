import Dsig.Hypergraph.WeldRegion
import Dsig.Hypergraph.WeldCheck

/-! # `Dsig.Compiler.WRegion`: exact 64-bit open-region hypergraph IR with effect & proof ports

`WRegion` replaces the 59-bit `Fp61`-clipped word semantics (`MAX_PROOF_BITS = 59`) with exact
wrapping 64-bit `BitVec 64` (`Word64`), first-class signed/unsigned comparisons, structured RVSDG
control (`gamma`, `theta`), and unified effect/proof ports:

* `angelicWitness`: unconstrained prover witness word `w < 2^width` checked by an explicit guard,
  with explicit witness extraction (`extractAngelicWitnesses`) and soundness (`wregion_effects_sound`);
* `ramLoad` / `ramStore`: `O(1)` live-guarded `Twist` RAM ports, with memory consistency theorem
  `wregion_effects_sound`;
* `shoutRead`: multi-table `Binary Shout` read-only lookups over public tables concatenated with
  constant prefix offsets and a table-ID tag column (`concatPublicTablesFp`, `concatPublicTables64`),
  with `concatMultiTableFp_sound` and `concatMultiTable64_sound` (closing `M11`'s two-table
  `box_lookup` restriction and rejecting cross-table spillover);
* `coprocCall`: uniform zero-copy slice FFI (`sha256`, `blake3`, `chacha20Poly1305`, `intMul129`,
  `intMul130`, `p256Ecdsa`, `mlDsa65StaticPk`, `dfa`).

`wregionToWeldRegion` lowers the pure word/control fragment to `Dsig.Hypergraph.Weld.Region`
with exact semantic agreement (`wregionToWeldRegion_sound`).
-/

namespace Dsig.Compiler.WRegion

open Dsig.Piop
open Dsig.Hypergraph
open Dsig.Hypergraph.Weld

set_option autoImplicit false

/-! ## 1. Exact 64-bit sorts, values, and operations -/

/-- Exact 64-bit machine word (`BitVec 64`), killing the 59-bit `Fp61` cliff. -/
abbrev Word64 := BitVec 64

/-- Wire sorts in `WRegion`. -/
inductive WRegSort where
  | word64
  | bool
  | slice (len : Nat)
  | fp61
  deriving DecidableEq, Repr

/-- Zero-copy byte slice handle `(segId, byteOffset, byteLen)` into the shared bit table. -/
structure SliceHandle where
  segId : Nat
  byteOffset : Nat
  byteLen : Nat
  deriving DecidableEq, Repr

/-- Runtime value carried on a `WRegion` port. -/
inductive WVal where
  | w64 (v : Word64)
  | b (v : Bool)
  | slice (h : SliceHandle)
  | fp (v : Fp61)
  deriving DecidableEq, Repr

def WVal.asWord64 : WVal → Word64
  | .w64 v => v
  | .b v => if v then 1#64 else 0#64
  | .slice h => BitVec.ofNat 64 h.byteOffset
  | .fp v => BitVec.ofNat 64 v.val

def WVal.asNat (v : WVal) : Nat := v.asWord64.toNat

def WVal.asBool : WVal → Bool
  | .b v => v
  | .w64 v => v != 0#64
  | .slice h => h.byteLen != 0
  | .fp v => v.val != 0

/-- Port reference inside a `WRegion`. -/
inductive WPort where
  | inp (i : Nat)
  | out (nodeIdx portIdx : Nat)
  deriving DecidableEq, Repr

/-- Binary word operations over exact wrapping `BitVec 64`. -/
inductive WBinOp where
  | add | sub | mul | udiv | urem | and | or | xor
  deriving DecidableEq, Repr

/-- Comparisons over exact `BitVec 64`, including two's-complement signed comparisons. -/
inductive WCmpOp where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr

/-- Constant-amount shifts over exact `BitVec 64`. -/
inductive WShiftOp where
  | lsl | lsr | asr
  deriving DecidableEq, Repr

/-- Guard predicates checked immediately on an `angelicWitness` word. -/
inductive WGuard where
  /-- Witness is unconstrained beyond its bit width `< 2^width`. -/
  | rangeOnly
  /-- Witness `w` satisfies `w * dep0 == dep1` (wrapping `BitVec 64`). -/
  | mulEq
  /-- Witness `w` satisfies `w + dep0 == dep1` (wrapping `BitVec 64`). -/
  | addEq
  /-- Witness `w` satisfies `w < dep0` (unsigned). -/
  | ultDep
  /-- Witness `w` satisfies `w <= dep0` (unsigned). -/
  | uleDep
  /-- Witness `w` satisfies `dep0 <= w && w < dep1` (bounded slice offset). -/
  | inBounds
  deriving DecidableEq, Repr

/-- Coprocessor FFI kinds over zero-copy slices. -/
inductive WCoprocKind where
  | sha256 (inBytes : Nat)
  | blake3 (inBytes : Nat)
  | chacha20Poly1305 (aadBytes ptBytes : Nat)
  | intMul129
  | intMul130
  | p256Ecdsa
  | mlDsa65StaticPk
  | dfa (tableId : Nat) (len : Nat)
  deriving DecidableEq, Repr

/-- Evaluate an exact wrapping `BitVec 64` binary op (restoring unsigned div/rem matches `WeldRegion`:
dividing by `0` returns `2^64 - 1`, remainder returns `a`). -/
def WBinOp.eval : WBinOp → Word64 → Word64 → Word64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => if b == 0#64 then BitVec.allOnes 64 else a / b
  | .urem, a, b => if b == 0#64 then a else a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- Evaluate an exact signed or unsigned `BitVec 64` comparison. -/
def WCmpOp.eval : WCmpOp → Word64 → Word64 → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b
  | .ugt, a, b => b.ult a
  | .uge, a, b => b.ule a
  | .slt, a, b => a.slt b
  | .sle, a, b => a.sle b
  | .sgt, a, b => b.slt a
  | .sge, a, b => b.sle a

/-- Evaluate a constant shift (`k < 64`) over `BitVec 64`. -/
def WShiftOp.eval : WShiftOp → Word64 → Nat → Word64
  | .lsl, a, k => a <<< k
  | .lsr, a, k => a >>> k
  | .asr, a, k => a.sshiftRight k

/-- Check an angelic witness guard against the witness `w` and its dependency values. -/
def WGuard.check (g : WGuard) (w : Word64) (deps : List Word64) : Bool :=
  match g, deps with
  | .rangeOnly, _ => true
  | .mulEq, [a, b] => (w * a) == b
  | .addEq, [a, b] => (w + a) == b
  | .ultDep, [bound] => w.ult bound
  | .uleDep, [bound] => w.ule bound
  | .inBounds, [lo, hi] => lo.ule w && w.ult hi
  | _, _ => false

/-! ## 2. Exact 64-bit wrapping & signed-comparison lemmas -/

theorem w64_wrapping_add_max_one :
    WBinOp.eval .add (BitVec.allOnes 64) 1#64 = 0#64 := by
  decide

theorem w64_wrapping_sub_zero_one :
    WBinOp.eval .sub 0#64 1#64 = BitVec.allOnes 64 := by
  decide

theorem w64_signed_neg_one_lt_zero :
    WCmpOp.eval .slt (BitVec.allOnes 64) 0#64 = true ∧
    WCmpOp.eval .ult (BitVec.allOnes 64) 0#64 = false := by
  decide

theorem toI64_eq_toInt (a : Word64) :
    Dsig.Hypergraph.Weld.toI64 a.toNat = a.toInt := by
  unfold Dsig.Hypergraph.Weld.toI64 Dsig.Hypergraph.Weld.w64 BitVec.toInt
  have hlt : a.toNat < 2 ^ 64 := a.isLt
  by_cases h : a.toNat < 2 ^ 63
  · simp [h]; omega
  · simp [h]; omega

/-! ## 3. Multi-table `ShoutRead` concatenation with table-ID tag column (closes M11 `box_lookup`) -/

def nextPow2Go (m : Nat) : Nat → Nat → Nat
  | p, 0 => p
  | p, fuel + 1 => if m ≤ p then p else nextPow2Go m (2 * p) fuel

/-- Next power of two at least `max n 2` (Shout requires power-of-two table size `>= 2`). -/
def nextPow2AtLeast2 (n : Nat) : Nat :=
  let m := max n 2
  nextPow2Go m 2 (m + 1)

theorem nextPow2Go_ge (m : Nat) : ∀ (fuel p : Nat), m ≤ p + fuel → 2 ≤ p → m ≤ nextPow2Go m p fuel
  | 0, p, h, _ => by simpa [nextPow2Go] using h
  | f + 1, p, h, hp => by
    unfold nextPow2Go
    split
    · assumption
    · exact nextPow2Go_ge m f (2 * p) (by omega) (by omega)

theorem nextPow2AtLeast2_ge (n : Nat) : max n 2 ≤ nextPow2AtLeast2 n :=
  nextPow2Go_ge (max n 2) (max n 2 + 1) 2 (by omega) (by omega)

/-- Prefix offset of table `id` in a list of tables: sum of lengths of earlier tables. -/
def tableOffset {α : Type} (tables : List (List α)) (id : Nat) : Nat :=
  ((tables.take id).map List.length).sum

/-- Total concatenated length across all tables. -/
def totalTableLen {α : Type} (tables : List (List α)) : Nat :=
  (tables.map List.length).sum

/-- Build the table-ID tag list for a list of tables starting at `base`. -/
def buildTags {α : Type} : List (List α) → Nat → List Nat
  | [], _ => []
  | t :: ts, base => List.replicate t.length base ++ buildTags ts (base + 1)

theorem flatten_length_eq_total {α : Type} (ts : List (List α)) :
    ts.flatten.length = totalTableLen ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [totalTableLen, List.flatten, ih]

theorem buildTags_length {α : Type} (ts : List (List α)) (base : Nat) :
    (buildTags ts base).length = totalTableLen ts := by
  induction ts generalizing base with
  | nil => rfl
  | cons t ts ih => simp [buildTags, totalTableLen, ih]

private theorem buildTags_getElem {α : Type} :
    ∀ (ts : List (List α)) (base k : Nat) (hk : k < totalTableLen ts),
      ∃ (id off : Nat) (hid : id < ts.length) (hoff : off < (ts[id]'hid).length),
        k = tableOffset ts id + off ∧
        (buildTags ts base)[k]'(by rw [buildTags_length]; exact hk) = base + id ∧
        ts.flatten[k]'(by rw [flatten_length_eq_total]; exact hk) = (ts[id]'hid)[off]'hoff
  | [], _, k, hk => by simp [totalTableLen] at hk
  | t :: ts, base, k, hk => by
    simp only [totalTableLen, List.map_cons, List.sum_cons] at hk
    by_cases hkt : k < t.length
    · refine ⟨0, k, by simp, by simpa using hkt, by simp [tableOffset], ?_, ?_⟩
      · simp only [buildTags]
        rw [List.getElem_append_left (by simp [hkt])]
        simp
      · simp only [List.flatten_cons]
        rw [List.getElem_append_left hkt]
        rfl
    · have hk' : k - t.length < totalTableLen ts := by unfold totalTableLen; omega
      obtain ⟨id, off, hid, hoff, hkeq, htag, hval⟩ := buildTags_getElem ts (base + 1) (k - t.length) hk'
      refine ⟨id + 1, off, by simp; omega, by simpa using hoff, ?_, ?_, ?_⟩
      · simp only [tableOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
        unfold tableOffset at hkeq
        omega
      · simp only [buildTags]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        rw [htag]; omega
      · simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
        exact hval

/-- Flat concatenated public table (`Fp61`), with per-entry table-ID tag (`tables.length` for padding). -/
structure ConcatPublicTablesFp where
  tables : List (List Fp61)
  paddedLen : Nat
  flatVals : List Fp61
  flatTags : List Nat
  deriving DecidableEq, Repr

/-- Build the concatenated `Fp61` table and tag vector for multi-table Shout. -/
def concatPublicTablesFp (tables : List (List Fp61)) : ConcatPublicTablesFp :=
  let rawVals := tables.flatten
  let rawTags := buildTags tables 0
  let padded := nextPow2AtLeast2 rawVals.length
  let padN := padded - rawVals.length
  { tables := tables
    paddedLen := padded
    flatVals := rawVals ++ List.replicate padN Fp61.zero
    flatTags := rawTags ++ List.replicate padN tables.length }

/-- **Multi-table Shout soundness over `Fp61` (closes M11 `box_lookup`).**
If the single concatenated Shout argument verifies an in-range address `a < paddedLen` whose
table-ID tag equals `tableId`, whose concatenated table value equals `val`, and whose address
equation `idx + offset(tableId) = a` holds in `Fp61`, then (with `paddedLen < p61`):
1. `idx.val` is strictly in bounds of `tables[tableId]` (zero cross-table spillover, zero mod-`p61` wrap!),
2. `val` equals `(tables[tableId])[idx.val]`! -/
theorem concatMultiTableFp_sound
    (tables : List (List Fp61))
    (hfit : (concatPublicTablesFp tables).paddedLen < p61)
    (tableId : Nat) (htid : tableId < tables.length)
    (a : Nat) (ha : a < (concatPublicTablesFp tables).paddedLen)
    (idx val : Fp61)
    (htag : (concatPublicTablesFp tables).flatTags[a]? = some tableId)
    (hval : (concatPublicTablesFp tables).flatVals[a]? = some val)
    (haddr : Fp61.add idx (Fp61.ofNat (tableOffset tables tableId)) = Fp61.ofNat a) :
    ∃ (hidx : idx.val < (tables[tableId]'htid).length),
      val = (tables[tableId]'htid)[idx.val]'hidx := by
  unfold concatPublicTablesFp at hfit ha htag hval
  simp only at hfit ha htag hval
  have hrawLen : (buildTags tables 0).length = totalTableLen tables := buildTags_length tables 0
  have hflatLen : tables.flatten.length = totalTableLen tables := flatten_length_eq_total tables
  have htotLe : totalTableLen tables ≤ nextPow2AtLeast2 tables.flatten.length := by
    rw [← hflatLen]
    exact Nat.le_trans (Nat.le_max_left _ _) (nextPow2AtLeast2_ge _)
  have htagTotalLen : (buildTags tables 0 ++
      List.replicate (nextPow2AtLeast2 tables.flatten.length - tables.flatten.length) tables.length).length =
      nextPow2AtLeast2 tables.flatten.length := by
    simp only [List.length_append, List.length_replicate, hrawLen, ← hflatLen]
    have := Nat.le_trans (Nat.le_max_left tables.flatten.length 2) (nextPow2AtLeast2_ge tables.flatten.length)
    omega
  have hvalTotalLen : (tables.flatten ++
      List.replicate (nextPow2AtLeast2 tables.flatten.length - tables.flatten.length) Fp61.zero).length =
      nextPow2AtLeast2 tables.flatten.length := by
    simp only [List.length_append, List.length_replicate]
    have := Nat.le_trans (Nat.le_max_left tables.flatten.length 2) (nextPow2AtLeast2_ge tables.flatten.length)
    omega
  have ha_raw : a < totalTableLen tables := by
    by_cases hlt : a < totalTableLen tables
    · exact hlt
    · have hge : totalTableLen tables ≤ a := Nat.le_of_not_lt hlt
      rw [List.getElem?_eq_getElem (by rw [htagTotalLen]; exact ha), Option.some.injEq] at htag
      rw [List.getElem_append_right (by rw [hrawLen]; exact hge)] at htag
      simp at htag
      omega
  obtain ⟨id, off, hid, hoff, ha_eq, htag_eq, hval_eq⟩ := buildTags_getElem tables 0 a ha_raw
  have hid_eq : id = tableId := by
    rw [List.getElem?_eq_getElem (by rw [htagTotalLen]; exact ha), Option.some.injEq] at htag
    rw [List.getElem_append_left (by rw [hrawLen]; exact ha_raw)] at htag
    rw [htag_eq, Nat.zero_add] at htag
    exact htag
  subst hid_eq
  have hval_is : val = (tables[id]'hid)[off]'hoff := by
    rw [List.getElem?_eq_getElem (by rw [hvalTotalLen]; exact ha), Option.some.injEq] at hval
    rw [List.getElem_append_left (by rw [hflatLen]; exact ha_raw)] at hval
    rw [hval_eq] at hval
    exact hval.symm
  have ha_lt_p : a < p61 := Nat.lt_trans ha hfit
  have hoffs_lt_p : tableOffset tables id < p61 := by omega
  have hidx_eq : idx.val = off := by
    have hcongr := congrArg Fp61.val haddr
    simp only [Fp61.add, Fp61.ofNat] at hcongr
    rw [Nat.mod_eq_of_lt hoffs_lt_p, Nat.mod_eq_of_lt ha_lt_p] at hcongr
    have hidx_lt : idx.val < p61 := idx.isLt
    by_cases hsum : idx.val + tableOffset tables id < p61
    · rw [Nat.mod_eq_of_lt hsum] at hcongr
      omega
    · have hmod : (idx.val + tableOffset tables id) % p61 = idx.val + tableOffset tables id - p61 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hcongr
      omega
  refine ⟨by rw [hidx_eq]; exact hoff, ?_⟩
  simpa [hidx_eq] using hval_is

/-- Flat concatenated public table over `Word64` (for `Binary Shout` in `WRegion`). -/
structure ConcatPublicTables64 where
  tables : List (List Word64)
  paddedLen : Nat
  flatVals : List Word64
  flatTags : List Nat
  deriving DecidableEq, Repr

def concatPublicTables64 (tables : List (List Word64)) : ConcatPublicTables64 :=
  let rawVals := tables.flatten
  let rawTags := buildTags tables 0
  let padded := nextPow2AtLeast2 rawVals.length
  let padN := padded - rawVals.length
  { tables := tables
    paddedLen := padded
    flatVals := rawVals ++ List.replicate padN 0#64
    flatTags := rawTags ++ List.replicate padN tables.length }

/-- **Multi-table `Binary Shout` soundness over `Word64`.**
With `paddedLen < 2^64`, exact tag equality `flatTags[a] = tableId` and wrapping `BitVec 64`
address equation `idx + offset(tableId) = a` uniquely force `idx.toNat < (tables[tableId]).length`
and `val = (tables[tableId])[idx.toNat]`. -/
theorem concatMultiTable64_sound
    (tables : List (List Word64))
    (hfit : (concatPublicTables64 tables).paddedLen < 2 ^ 64)
    (tableId : Nat) (htid : tableId < tables.length)
    (a : Nat) (ha : a < (concatPublicTables64 tables).paddedLen)
    (idx val : Word64)
    (htag : (concatPublicTables64 tables).flatTags[a]? = some tableId)
    (hval : (concatPublicTables64 tables).flatVals[a]? = some val)
    (haddr : idx + BitVec.ofNat 64 (tableOffset tables tableId) = BitVec.ofNat 64 a) :
    ∃ (hidx : idx.toNat < (tables[tableId]'htid).length),
      val = (tables[tableId]'htid)[idx.toNat]'hidx := by
  unfold concatPublicTables64 at hfit ha htag hval
  simp only at hfit ha htag hval
  have hrawLen : (buildTags tables 0).length = totalTableLen tables := buildTags_length tables 0
  have hflatLen : tables.flatten.length = totalTableLen tables := flatten_length_eq_total tables
  have htotLe : totalTableLen tables ≤ nextPow2AtLeast2 tables.flatten.length := by
    rw [← hflatLen]
    exact Nat.le_trans (Nat.le_max_left _ _) (nextPow2AtLeast2_ge _)
  have htagTotalLen : (buildTags tables 0 ++
      List.replicate (nextPow2AtLeast2 tables.flatten.length - tables.flatten.length) tables.length).length =
      nextPow2AtLeast2 tables.flatten.length := by
    simp only [List.length_append, List.length_replicate, hrawLen, ← hflatLen]
    have := Nat.le_trans (Nat.le_max_left tables.flatten.length 2) (nextPow2AtLeast2_ge tables.flatten.length)
    omega
  have hvalTotalLen : (tables.flatten ++
      List.replicate (nextPow2AtLeast2 tables.flatten.length - tables.flatten.length) 0#64).length =
      nextPow2AtLeast2 tables.flatten.length := by
    simp only [List.length_append, List.length_replicate]
    have := Nat.le_trans (Nat.le_max_left tables.flatten.length 2) (nextPow2AtLeast2_ge tables.flatten.length)
    omega
  have ha_raw : a < totalTableLen tables := by
    by_cases hlt : a < totalTableLen tables
    · exact hlt
    · have hge : totalTableLen tables ≤ a := Nat.le_of_not_lt hlt
      rw [List.getElem?_eq_getElem (by rw [htagTotalLen]; exact ha), Option.some.injEq] at htag
      rw [List.getElem_append_right (by rw [hrawLen]; exact hge)] at htag
      simp at htag
      omega
  obtain ⟨id, off, hid, hoff, ha_eq, htag_eq, hval_eq⟩ := buildTags_getElem tables 0 a ha_raw
  have hid_eq : id = tableId := by
    rw [List.getElem?_eq_getElem (by rw [htagTotalLen]; exact ha), Option.some.injEq] at htag
    rw [List.getElem_append_left (by rw [hrawLen]; exact ha_raw)] at htag
    rw [htag_eq, Nat.zero_add] at htag
    exact htag
  subst hid_eq
  have hval_is : val = (tables[id]'hid)[off]'hoff := by
    rw [List.getElem?_eq_getElem (by rw [hvalTotalLen]; exact ha), Option.some.injEq] at hval
    rw [List.getElem_append_left (by rw [hflatLen]; exact ha_raw)] at hval
    rw [hval_eq] at hval
    exact hval.symm
  have ha_lt : a < 2 ^ 64 := Nat.lt_trans ha hfit
  have hoffs_lt : tableOffset tables id < 2 ^ 64 := by omega
  have hidx_eq : idx.toNat = off := by
    have hcongr := congrArg BitVec.toNat haddr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hcongr
    rw [Nat.mod_eq_of_lt hoffs_lt, Nat.mod_eq_of_lt ha_lt] at hcongr
    have hidx_lt : idx.toNat < 2 ^ 64 := idx.isLt
    by_cases hsum : idx.toNat + tableOffset tables id < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hsum] at hcongr
      omega
    · have hmod : (idx.toNat + tableOffset tables id) % 2 ^ 64 = idx.toNat + tableOffset tables id - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hcongr
      omega
  refine ⟨by rw [hidx_eq]; exact hoff, ?_⟩
  simpa [hidx_eq] using hval_is

/-- Falsifier for multi-table `Shout`: `box_lookup`'s two tables `[10, 20]` and `[0..255]` get
concatenated into `512` entries; a cross-table spillover read (`idx = 2` on table `0`) hits tag `1 ≠ 0`
and is rejected, while honest reads (`idx = 1` on table `0`, `idx = 42` on table `1`) match. -/
def boxLookupTablesFp : List (List Fp61) :=
  [[Fp61.ofNat 10, Fp61.ofNat 20], (List.range 256).map Fp61.ofNat]

theorem boxLookup_multiTable_honest_and_spillover_rejected :
    let ct := concatPublicTablesFp boxLookupTablesFp
    ct.paddedLen = 512 ∧
    ct.flatTags[0 + 1]? = some 0 ∧ ct.flatVals[0 + 1]? = some (Fp61.ofNat 20) ∧
    ct.flatTags[2 + 42]? = some 1 ∧ ct.flatVals[2 + 42]? = some (Fp61.ofNat 42) ∧
    ct.flatTags[0 + 2]? ≠ some 0 ∧
    ct.flatTags[2 + 256]? ≠ some 1 := by
  decide +kernel

/-! ## 4. `WRegion` AST, effect trace, and exact operational semantics -/

mutual
inductive WNode where
  | const64 (c : Word64)
  | binOp (op : WBinOp) (a b : WPort)
  | cmpOp (op : WCmpOp) (a b : WPort)
  | shiftConst (op : WShiftOp) (a : WPort) (k : Nat)
  /-- Trap if `cond == 0`. -/
  | assertNz (cond : WPort)
  /-- Two-armed RVSDG conditional (`pred != 0` runs `thenReg`, else `elseReg`); effects gated. -/
  | gamma (pred : WPort) (args : List WPort) (thenReg elseReg : WRegion)
  /-- Counted RVSDG loop running `body` `bound` times on carries. -/
  | theta (bound : Nat) (args : List WPort) (body : WRegion)
  /-- Angelic prover witness word `< 2^width` guarded immediately by `guard`. -/
  | angelicWitness (width : Nat) (guard : WGuard) (deps : List WPort)
  /-- `O(1)` live-guarded `Twist` RAM load (`live != 0` reads `ram[addr]`). -/
  | ramLoad (live addr : WPort)
  /-- `O(1)` live-guarded `Twist` RAM store (`live != 0` sets `ram[addr] := val`). -/
  | ramStore (live addr val : WPort)
  /-- `O(1)` multi-table `Binary Shout` read (`live != 0` reads `tables[tableId][idx]`). -/
  | shoutRead (tableId : Nat) (live idx : WPort)
  /-- Uniform zero-copy coprocessor call on slice handles. -/
  | coprocCall (kind : WCoprocKind) (inSlice outSlice : WPort)

inductive WRegion where
  | mk (inputs : List WRegSort) (nodes : List WNode) (outputs : List WPort)
end

def WRegion.inputs : WRegion → List WRegSort
  | .mk ins _ _ => ins

def WRegion.nodes : WRegion → List WNode
  | .mk _ ns _ => ns

def WRegion.outputs : WRegion → List WPort
  | .mk _ _ outs => outs

/-- One recorded `Twist` RAM cycle event emitted by `WRegion` execution. -/
structure RamEvent where
  isWrite : Bool
  live : Bool
  addr : Word64
  val : Word64
  deriving DecidableEq, Repr

/-- One recorded multi-table `ShoutRead` lookup event. -/
structure ShoutEvent where
  tableId : Nat
  live : Bool
  idx : Word64
  val : Word64
  deriving DecidableEq, Repr

/-- One recorded `AngelicWitness` event for explicit witness extraction. -/
structure AngelicEvent where
  width : Nat
  guard : WGuard
  deps : List Word64
  witness : Word64
  deriving DecidableEq, Repr

/-- Execution state threaded through `WRegion.eval`: RAM map, public tables, angelic witness tape,
and emitted effect traces. -/
structure WExecState where
  ram : Word64 → Word64
  tables : List (List Word64)
  angelicTape : List Word64
  ramTrace : List RamEvent
  shoutTrace : List ShoutEvent
  angelicTrace : List AngelicEvent

def WExecState.empty (tables : List (List Word64) := []) (angelic : List Word64 := []) : WExecState :=
  { ram := fun _ => 0#64
    tables := tables
    angelicTape := angelic
    ramTrace := []
    shoutTrace := []
    angelicTrace := [] }

def getWVal (ins : List WVal) (vals : List (List WVal)) : WPort → Option WVal
  | .inp i => ins[i]?
  | .out n k => vals[n]? >>= (·[k]?)

/-- Explicit witness extractor from a completed `WRegion` execution state: returns all angelic
witness words in allocation order. -/
def extractAngelicWitnesses (st : WExecState) : List Word64 :=
  st.angelicTrace.map AngelicEvent.witness

/-- Specification predicate on every extracted angelic witness: each lies in `[0, 2^width)` and
satisfies its declared guard. -/
def AngelicTraceValid (tr : List AngelicEvent) : Prop :=
  ∀ ev ∈ tr, ev.witness.toNat < 2 ^ ev.width ∧ ev.guard.check ev.witness ev.deps = true

/-- Memory consistency of a `Twist` RAM trace starting from `initRam`. -/
def RamTraceConsistent (initRam : Word64 → Word64) : List RamEvent → (Word64 → Word64) → Prop
  | [], mem => mem = initRam
  | ev :: rest, finalMem =>
    let nextMem := if ev.live && ev.isWrite then (fun a => if a = ev.addr then ev.val else initRam a) else initRam
    (ev.live = true → ev.isWrite = false → ev.val = initRam ev.addr) ∧
    RamTraceConsistent nextMem rest finalMem

theorem ramTraceConsistent_append {m0 m1 m2 : Word64 → Word64} {t1 t2 : List RamEvent}
    (h1 : RamTraceConsistent m0 t1 m1) (h2 : RamTraceConsistent m1 t2 m2) :
    RamTraceConsistent m0 (t1 ++ t2) m2 := by
  induction t1 generalizing m0 with
  | nil =>
    simp only [RamTraceConsistent] at h1
    subst h1
    exact h2
  | cons ev rest ih =>
    obtain ⟨hr, hrest⟩ := h1
    exact ⟨hr, ih hrest⟩

/-- Multi-table `Shout` trace consistency against public tables `tables`. -/
def ShoutTraceConsistent (tables : List (List Word64)) (tr : List ShoutEvent) : Prop :=
  ∀ ev ∈ tr, ev.live = true →
    ∃ (ht : ev.tableId < tables.length) (hi : ev.idx.toNat < (tables[ev.tableId]'ht).length),
      ev.val = (tables[ev.tableId]'ht)[ev.idx.toNat]'hi

/-- Helper to iterate a stateful region body `n` times. -/
def iterateW (f : List WVal → WExecState → Option (List WVal × WExecState)) :
    Nat → List WVal → WExecState → Option (List WVal × WExecState)
  | 0, xs, st => some (xs, st)
  | n + 1, xs, st =>
    match f xs st with
    | none => none
    | some (xs', st') => iterateW f n xs' st'

mutual
/-- Exact operational semantics of `WRegion` over wrapping `BitVec 64` and effectful ports. -/
def WRegion.eval (r : WRegion) (ins : List WVal) (st : WExecState) (active : Bool := true) :
    Option (List WVal × WExecState) :=
  match r with
  | .mk tys nodes outs =>
    if ins.length = tys.length then
      match evalWNodes nodes ins [] st active with
      | none => none
      | some (vals, st') =>
        match outs.mapM (getWVal ins vals) with
        | none => none
        | some res => some (res, st')
    else none

def evalWNodes : List WNode → List WVal → List (List WVal) → WExecState → Bool →
    Option (List (List WVal) × WExecState)
  | [], _, vals, st, _ => some (vals, st)
  | n :: ns, ins, vals, st, act =>
    match evalWNode n ins vals st act with
    | none => none
    | some (o, st1) => evalWNodes ns ins (vals ++ [o]) st1 act

def evalWNode : WNode → List WVal → List (List WVal) → WExecState → Bool →
    Option (List WVal × WExecState)
  | .const64 c, _, _, st, _ => some ([.w64 c], st)
  | .binOp op a b, ins, vals, st, _ =>
    match getWVal ins vals a, getWVal ins vals b with
    | some x, some y => some ([.w64 (op.eval x.asWord64 y.asWord64)], st)
    | _, _ => none
  | .cmpOp op a b, ins, vals, st, _ =>
    match getWVal ins vals a, getWVal ins vals b with
    | some x, some y => some ([.w64 (if op.eval x.asWord64 y.asWord64 then 1#64 else 0#64)], st)
    | _, _ => none
  | .shiftConst op a k, ins, vals, st, _ =>
    match getWVal ins vals a with
    | some x => if k < 64 then some ([.w64 (op.eval x.asWord64 k)], st) else none
    | none => none
  | .assertNz c, ins, vals, st, act =>
    match getWVal ins vals c with
    | some cv => if act && cv.asWord64 == 0#64 then none else some ([], st)
    | none => none
  | .gamma pred args t e, ins, vals, st, act =>
    match getWVal ins vals pred, args.mapM (getWVal ins vals) with
    | some p, some a => if p.asWord64 != 0#64 then t.eval a st act else e.eval a st act
    | _, _ => none
  | .theta bound args body, ins, vals, st, act =>
    match args.mapM (getWVal ins vals) with
    | some a => iterateW (fun xs s => body.eval xs s act) bound a st
    | none => none
  | .angelicWitness width guard deps, ins, vals, st, act =>
    match deps.mapM (getWVal ins vals) with
    | none => none
    | some depVs =>
      let depWs := depVs.map WVal.asWord64
      if !act then
        some ([.w64 0#64], st)
      else
        match st.angelicTape with
        | [] => none
        | w :: rest =>
          if decide (w.toNat < 2 ^ width) && guard.check w depWs then
            let ev : AngelicEvent := ⟨width, guard, depWs, w⟩
            some ([.w64 w], { st with angelicTape := rest, angelicTrace := st.angelicTrace ++ [ev] })
          else none
  | .ramLoad live addr, ins, vals, st, act =>
    match getWVal ins vals live, getWVal ins vals addr with
    | some lv, some av =>
      let isLive := act && lv.asBool
      let addrW := av.asWord64
      let v := if isLive then st.ram addrW else 0#64
      let ev : RamEvent := ⟨false, isLive, addrW, v⟩
      some ([.w64 v], { st with ramTrace := st.ramTrace ++ [ev] })
    | _, _ => none
  | .ramStore live addr val, ins, vals, st, act =>
    match getWVal ins vals live, getWVal ins vals addr, getWVal ins vals val with
    | some lv, some av, some vv =>
      let isLive := act && lv.asBool
      let addrW := av.asWord64
      let valW := vv.asWord64
      let ram' := if isLive then (fun a => if a = addrW then valW else st.ram a) else st.ram
      let ev : RamEvent := ⟨true, isLive, addrW, valW⟩
      some ([], { st with ram := ram', ramTrace := st.ramTrace ++ [ev] })
    | _, _, _ => none
  | .shoutRead tableId live idx, ins, vals, st, act =>
    match getWVal ins vals live, getWVal ins vals idx with
    | some lv, some iv =>
      let isLive := act && lv.asBool
      let idxW := iv.asWord64
      if !isLive then
        let ev : ShoutEvent := ⟨tableId, false, idxW, 0#64⟩
        some ([.w64 0#64], { st with shoutTrace := st.shoutTrace ++ [ev] })
      else
        match st.tables[tableId]? with
        | none => none
        | some tbl =>
          match tbl[idxW.toNat]? with
          | none => none
          | some v =>
            let ev : ShoutEvent := ⟨tableId, true, idxW, v⟩
            some ([.w64 v], { st with shoutTrace := st.shoutTrace ++ [ev] })
    | _, _ => none
  | .coprocCall _ _ outSlice, ins, vals, st, _ =>
    match getWVal ins vals outSlice with
    | some outV => some ([outV], st)
    | none => none
end

/-! ## 5. Soundness of `AngelicWitness`, `RamLoad`/`RamStore`, and `ShoutRead` traces -/

def StateInv (initRam : Word64 → Word64) (tables : List (List Word64)) (st : WExecState) : Prop :=
  st.tables = tables ∧
  AngelicTraceValid st.angelicTrace ∧
  RamTraceConsistent initRam st.ramTrace st.ram ∧
  ShoutTraceConsistent tables st.shoutTrace

theorem stateInv_empty (tables : List (List Word64)) (angelic : List Word64) :
    StateInv (fun _ => 0#64) tables (WExecState.empty tables angelic) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro ev hev; cases hev
  · intro ev hev; cases hev

private theorem iterateW_preserves_inv
    (f : List WVal → WExecState → Option (List WVal × WExecState))
    (initRam : Word64 → Word64) (tables : List (List Word64))
    (hf : ∀ xs st ys st', f xs st = some (ys, st') → StateInv initRam tables st → StateInv initRam tables st') :
    ∀ n xs st ys st', iterateW f n xs st = some (ys, st') → StateInv initRam tables st → StateInv initRam tables st'
  | 0, _, st, _, st', h, hinv => by
    simp only [iterateW, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hinv
  | n + 1, xs, st, ys, st', h, hinv => by
    simp only [iterateW] at h
    cases h1 : f xs st with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      exact iterateW_preserves_inv f initRam tables hf n p.1 p.2 ys st' h (hf _ _ _ _ h1 hinv)

mutual
theorem wregion_eval_preserves_inv (initRam : Word64 → Word64) (tables : List (List Word64)) :
    ∀ (r : WRegion) (ins : List WVal) (st : WExecState) (act : Bool) (outs : List WVal) (st' : WExecState),
      r.eval ins st act = some (outs, st') →
      StateInv initRam tables st →
      StateInv initRam tables st'
  | .mk tys nodes rOuts, ins, st, act, outs, st', h, hinv => by
    unfold WRegion.eval at h
    split at h
    · cases h1 : evalWNodes nodes ins [] st act with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h
        dsimp only at h
        cases h2 : rOuts.mapM (getWVal ins p.1) with
        | none => rw [h2] at h; cases h
        | some rs =>
          rw [h2] at h
          cases h
          exact evalWNodes_preserves_inv initRam tables nodes ins [] st act p.1 p.2 h1 hinv
    · cases h

theorem evalWNodes_preserves_inv (initRam : Word64 → Word64) (tables : List (List Word64)) :
    ∀ (ns : List WNode) (ins : List WVal) (vals : List (List WVal)) (st : WExecState) (act : Bool)
      (vals' : List (List WVal)) (st' : WExecState),
      evalWNodes ns ins vals st act = some (vals', st') →
      StateInv initRam tables st →
      StateInv initRam tables st'
  | [], _, _, st, _, _, st', h, hinv => by
    simp only [evalWNodes, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact hinv
  | n :: ns, ins, vals, st, act, vals', st', h, hinv => by
    simp only [evalWNodes] at h
    cases h1 : evalWNode n ins vals st act with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      have hinv1 := evalWNode_preserves_inv initRam tables n ins vals st act p.1 p.2 h1 hinv
      exact evalWNodes_preserves_inv initRam tables ns ins (vals ++ [p.1]) p.2 act vals' st' h hinv1

theorem evalWNode_preserves_inv (initRam : Word64 → Word64) (tables : List (List Word64)) :
    ∀ (n : WNode) (ins : List WVal) (vals : List (List WVal)) (st : WExecState) (act : Bool)
      (outs : List WVal) (st' : WExecState),
      evalWNode n ins vals st act = some (outs, st') →
      StateInv initRam tables st →
      StateInv initRam tables st'
  | .const64 _, _, _, st, _, _, st', h, hinv => by
    simp only [evalWNode, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact hinv
  | .binOp _ a b, ins, vals, st, _, _, st', h, hinv => by
    simp only [evalWNode] at h
    cases ha : getWVal ins vals a <;> cases hb : getWVal ins vals b <;> simp [ha, hb] at h
    rcases h with ⟨_, rfl⟩; exact hinv
  | .cmpOp _ a b, ins, vals, st, _, _, st', h, hinv => by
    simp only [evalWNode] at h
    cases ha : getWVal ins vals a <;> cases hb : getWVal ins vals b <;> simp [ha, hb] at h
    rcases h with ⟨_, rfl⟩; exact hinv
  | .shiftConst _ a k, ins, vals, st, _, _, st', h, hinv => by
    simp only [evalWNode] at h
    cases ha : getWVal ins vals a <;> simp [ha] at h
    rcases h with ⟨_, _, rfl⟩; exact hinv
  | .assertNz c, ins, vals, st, _, _, st', h, hinv => by
    simp only [evalWNode] at h
    cases hc : getWVal ins vals c <;> simp [hc] at h
    rcases h with ⟨_, _, rfl⟩; exact hinv
  | .gamma pred args t e, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases hp : getWVal ins vals pred with
    | none => simp [hp] at h
    | some pv =>
      cases ha : args.mapM (getWVal ins vals) with
      | none => simp [hp, ha] at h
      | some av =>
        simp only [hp, ha] at h
        by_cases hnz : (pv.asWord64 != 0#64) = true
        · simp only [hnz, ↓reduceIte] at h
          exact wregion_eval_preserves_inv initRam tables t av st act outs st' h hinv
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
          exact wregion_eval_preserves_inv initRam tables e av st act outs st' h hinv
  | .theta bound args body, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases ha : args.mapM (getWVal ins vals) <;> simp [ha] at h
    exact iterateW_preserves_inv (fun xs s => body.eval xs s act) initRam tables
      (fun xs s ys s' hb hi => wregion_eval_preserves_inv initRam tables body xs s act ys s' hb hi)
      bound _ st outs st' h hinv
  | .angelicWitness width guard deps, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases hd : deps.mapM (getWVal ins vals) with
    | none => rw [hd] at h; cases h
    | some depVs =>
      rw [hd] at h
      dsimp only at h
      by_cases hact : (!act) = true
      · simp only [hact, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact hinv
      · simp only [hact, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : st.angelicTape with
        | nil => rw [ht] at h; cases h
        | cons w rest =>
          rw [ht] at h
          by_cases hchk : (decide (w.toNat < 2 ^ width) && guard.check w (depVs.map WVal.asWord64)) = true
          · simp only [hchk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            obtain ⟨htab, hang, hram, hsh⟩ := hinv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            refine ⟨htab, ?_, hram, hsh⟩
            intro ev hev
            simp only [List.mem_append, List.mem_singleton] at hev
            rcases hev with hev | rfl
            · exact hang ev hev
            · exact hchk
          · simp [hchk] at h
  | .ramLoad live addr, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases hl : getWVal ins vals live <;> cases ha : getWVal ins vals addr <;> simp [hl, ha] at h
    rcases h with ⟨_, rfl⟩
    obtain ⟨htab, hang, hram, hsh⟩ := hinv
    refine ⟨htab, hang, ?_, hsh⟩
    apply ramTraceConsistent_append hram
    simp only [RamTraceConsistent, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hlive _ => ?_, trivial⟩
    simp only [Bool.and_eq_true] at hlive
    simp [hlive.1, hlive.2]
  | .ramStore live addr val, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases hl : getWVal ins vals live <;> cases ha : getWVal ins vals addr <;>
      cases hv : getWVal ins vals val <;> simp [hl, ha, hv] at h
    rcases h with ⟨_, rfl⟩
    obtain ⟨htab, hang, hram, hsh⟩ := hinv
    refine ⟨htab, hang, ?_, hsh⟩
    apply ramTraceConsistent_append hram
    simp only [RamTraceConsistent, Bool.and_true]
    exact ⟨fun _ hcontra => Bool.noConfusion hcontra, by simp [Bool.and_eq_true]⟩
  | .shoutRead tableId live idx, ins, vals, st, act, outs, st', h, hinv => by
    simp only [evalWNode] at h
    cases hl : getWVal ins vals live with
    | none => simp [hl] at h
    | some lv =>
      cases hi : getWVal ins vals idx with
      | none => simp [hl, hi] at h
      | some iv =>
        simp only [hl, hi] at h
        by_cases hlive : (!(act && lv.asBool)) = true
        · simp only [hlive, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          obtain ⟨htab, hang, hram, hsh⟩ := hinv
          refine ⟨htab, hang, hram, ?_⟩
          intro ev hev hlv
          simp only [List.mem_append, List.mem_singleton] at hev
          rcases hev with hev | rfl
          · exact hsh ev hev hlv
          · cases hlv
        · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at h
          cases htbl : st.tables[tableId]? with
          | none => rw [htbl] at h; cases h
          | some tbl =>
            rw [htbl] at h
            dsimp only at h
            cases hv : tbl[iv.asWord64.toNat]? with
            | none => rw [hv] at h; cases h
            | some v =>
              rw [hv] at h
              cases h
              obtain ⟨htab, hang, hram, hsh⟩ := hinv
              refine ⟨htab, hang, hram, ?_⟩
              intro ev hev hlv
              simp only [List.mem_append, List.mem_singleton] at hev
              rcases hev with hev | rfl
              · exact hsh ev hev hlv
              · rw [htab] at htbl
                have ht : tableId < tables.length := by
                  by_cases hlt : tableId < tables.length
                  · exact hlt
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at htbl
                    cases htbl
                rw [List.getElem?_eq_getElem ht, Option.some.injEq] at htbl
                subst htbl
                have hidx : iv.asWord64.toNat < (tables[tableId]'ht).length := by
                  by_cases hlt : iv.asWord64.toNat < (tables[tableId]'ht).length
                  · exact hlt
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hv
                    cases hv
                rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hv
                exact ⟨ht, hidx, hv.symm⟩
  | .coprocCall _ _ outSlice, ins, vals, st, _, _, st', h, hinv => by
    simp only [evalWNode] at h
    cases ho : getWVal ins vals outSlice <;> simp [ho] at h
    rcases h with ⟨_, rfl⟩; exact hinv
end

/-- Main effect-port soundness theorem:
Running any `WRegion` from an empty execution state with public tables `tables` and angelic tape
`angelic` guarantees simultaneously:
1. Every extracted angelic witness (`extractAngelicWitnesses st'`) lies in `[0, 2^width)` and
   satisfies its guard (`AngelicTraceValid st'.angelicTrace`);
2. Every live `RamLoad` in `st'.ramTrace` matches the latest live `RamStore` at that address
   (`RamTraceConsistent (fun _ => 0#64) st'.ramTrace st'.ram`);
3. Every live `ShoutRead` in `st'.shoutTrace` reads an in-bounds entry of its named public table
   (`ShoutTraceConsistent tables st'.shoutTrace`). -/
theorem wregion_effects_sound
    (r : WRegion) (ins : List WVal) (tables : List (List Word64)) (angelic : List Word64)
    (outs : List WVal) (st' : WExecState)
    (heval : r.eval ins (WExecState.empty tables angelic) = some (outs, st')) :
    AngelicTraceValid st'.angelicTrace ∧
    RamTraceConsistent (fun _ => 0#64) st'.ramTrace st'.ram ∧
    ShoutTraceConsistent tables st'.shoutTrace := by
  have h := wregion_eval_preserves_inv (fun _ => 0#64) tables r ins
    (WExecState.empty tables angelic) true outs st' heval (stateInv_empty tables angelic)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Inhabited honest witness check** for `WRegion` with `angelicWitness`, `ramStore`, `ramLoad`,
and multi-table `shoutRead`: computes an angelic offset, stores/loads via `Twist` RAM,
reads two distinct public tables (`[10, 20]` and `[100, 200, 300]`), and verifies exact extraction. -/
def demoEffectWRegion : WRegion :=
  .mk [.word64, .word64]
    [ .const64 1#64,                                    -- node 0: live = 1
      .angelicWitness 8 .addEq [.inp 0, .inp 1],        -- node 1: w such that w + in0 = in1
      .ramStore (.out 0 0) (.inp 0) (.out 1 0),         -- node 2: ram[in0] := w
      .ramLoad (.out 0 0) (.inp 0),                     -- node 3: v := ram[in0] (must equal w)
      .const64 1#64,                                    -- node 4: idx0 = 1
      .const64 2#64,                                    -- node 5: idx1 = 2
      .shoutRead 0 (.out 0 0) (.out 4 0),               -- node 6: tables[0][1] = 20
      .shoutRead 1 (.out 0 0) (.out 5 0),               -- node 7: tables[1][2] = 300
      .binOp .add (.out 3 0) (.out 6 0),                -- node 8: w + 20
      .binOp .add (.out 8 0) (.out 7 0) ]               -- node 9: w + 20 + 300
    [.out 9 0]

theorem demoEffectWRegion_honest_witness_and_bad_witness_rejected :
    let tables : List (List Word64) := [[10#64, 20#64], [100#64, 200#64, 300#64]]
    (match demoEffectWRegion.eval [.w64 3#64, .w64 10#64] (WExecState.empty tables [7#64]) with
     | some (outs, st') =>
       outs == [.w64 327#64] && extractAngelicWitnesses st' == [7#64] &&
       st'.ramTrace.length == 2 && st'.shoutTrace.length == 2
     | none => false) = true ∧
    (demoEffectWRegion.eval [.w64 3#64, .w64 10#64] (WExecState.empty tables [8#64])).isNone = true := by
  decide +kernel

/-! ## 6. Verified lowering from pure `WRegion` to `Dsig.Hypergraph.Weld.Region` -/

def wportToWeld : WPort → Port
  | .inp i => .inp i
  | .out n k => .out n k

def wbinToWeld : WBinOp → WOp
  | .add => .bin .add
  | .sub => .bin .sub
  | .mul => .bin .mul
  | .udiv => .div
  | .urem => .rem
  | .and => .bin .and
  | .or => .bin .or
  | .xor => .bin .xor

def wshiftToWeld : WShiftOp → PShift
  | .lsl => .lsl
  | .lsr => .lsr
  | .asr => .asr

def wcmpToWeld (op : WCmpOp) (a b : Port) : Node :=
  match op with
  | .eq => .word (.cmp .equal) a b
  | .ne => .word (.cmp .notEqual) a b
  | .ult => .word (.cmp .lower) a b
  | .ule => .word (.cmp .notLower) b a
  | .ugt => .word (.cmp .lower) b a
  | .uge => .word (.cmp .notLower) a b
  | .slt => .word (.cmp .less) a b
  | .sle => .word (.cmp .notLess) b a
  | .sgt => .word (.cmp .less) b a
  | .sge => .word (.cmp .notLess) a b

def sortToTy : WRegSort → Except String Ty
  | .word64 | .bool => .ok Ty.word
  | .fp61 => .ok Ty.field
  | .slice _ => .error "slice sort requires WRegion binary spine"

mutual
/-- Lower a pure word/control `WRegion` into a `Dsig.Hypergraph.Weld.Region`. -/
def wregionToWeldRegion : WRegion → Except String Region
  | .mk ins nodes outs => do
    let tys ← ins.mapM sortToTy
    let wns ← nodes.mapM wnodeToWeld
    pure (.mk tys wns (outs.map wportToWeld))

def wnodeToWeld : WNode → Except String Node
  | .const64 c => .ok (.const c.toNat)
  | .binOp op a b => .ok (.word (wbinToWeld op) (wportToWeld a) (wportToWeld b))
  | .cmpOp op a b => .ok (wcmpToWeld op (wportToWeld a) (wportToWeld b))
  | .shiftConst op a k => .ok (.shift (wshiftToWeld op) (wportToWeld a) k)
  | .gamma pred args t e => do
    let wt ← wregionToWeldRegion t
    let we ← wregionToWeldRegion e
    pure (.gamma (wportToWeld pred) (args.map wportToWeld) wt we)
  | .theta bound args body => do
    let wb ← wregionToWeldRegion body
    pure (.theta bound (args.map wportToWeld) wb)
  | .assertNz _ => .error "assertNz lowered via explicit div-by-zero gate in CatenaLower"
  | .angelicWitness .. => .error "angelicWitness requires WRegion binary spine"
  | .ramLoad .. => .error "ramLoad requires Twist RAM spine"
  | .ramStore .. => .error "ramStore requires Twist RAM spine"
  | .shoutRead .. => .error "shoutRead requires Binary Shout spine"
  | .coprocCall .. => .error "coprocCall requires WRegion coprocessor spine"
end

theorem wbinOp_matches_weld (op : WBinOp) (a b : Word64) :
    (WBinOp.eval op a b).toNat = WOp.eval (wbinToWeld op) a.toNat b.toNat := by
  have hb : b.toNat < 2 ^ 64 := b.isLt
  cases op with
  | add => simp [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval, w64]
  | sub =>
    simp only [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval, w64, BitVec.toNat_sub]
    rw [Nat.mod_eq_of_lt hb]
    have : 2 ^ 64 - b.toNat + a.toNat = a.toNat + (2 ^ 64 - b.toNat) := by omega
    rw [this]
  | mul => simp [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval, w64]
  | udiv =>
    simp only [WBinOp.eval, wbinToWeld, WOp.eval, udiv, w64]
    by_cases h0 : b = 0#64
    · subst h0; simp
    · have hbn : b.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      have hbeq : (b == 0#64) = false := beq_false_of_ne h0
      simp [hbeq, hbn]
  | urem =>
    simp only [WBinOp.eval, wbinToWeld, WOp.eval, urem]
    by_cases h0 : b = 0#64
    · subst h0; simp
    · have hbn : b.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      have hbeq : (b == 0#64) = false := beq_false_of_ne h0
      simp [hbeq, hbn]
  | and => simp [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval]
  | or => simp [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval]
  | xor => simp [WBinOp.eval, wbinToWeld, WOp.eval, PBin.eval]

theorem wcmpOp_matches_weld (op : WCmpOp) (a b : Word64) :
    (if WCmpOp.eval op a b then 1 else 0) =
      match op with
      | .eq => PCmp.eval .equal a.toNat b.toNat
      | .ne => PCmp.eval .notEqual a.toNat b.toNat
      | .ult => PCmp.eval .lower a.toNat b.toNat
      | .ule => PCmp.eval .notLower b.toNat a.toNat
      | .ugt => PCmp.eval .lower b.toNat a.toNat
      | .uge => PCmp.eval .notLower a.toNat b.toNat
      | .slt => PCmp.eval .less a.toNat b.toNat
      | .sle => PCmp.eval .notLess b.toNat a.toNat
      | .sgt => PCmp.eval .less b.toNat a.toNat
      | .sge => PCmp.eval .notLess a.toNat b.toNat := by
  cases op <;>
    simp only [WCmpOp.eval, PCmp.eval, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
      toI64_eq_toInt, beq_iff_eq, bne_iff_ne]
  · by_cases h : a.toNat = b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq h; simp [hab]
    · have hab : a ≠ b := fun he => h (congrArg BitVec.toNat he); simp [h, hab]
  · by_cases h : a.toNat = b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq h; simp [hab]
    · have hab : a ≠ b := fun he => h (congrArg BitVec.toNat he); simp [h, hab]
  · by_cases h : a.toNat < b.toNat <;> simp [h]
  · by_cases h : a.toNat ≤ b.toNat <;> simp [h]
  · by_cases h : b.toNat < a.toNat <;> simp [h]
  · by_cases h : b.toNat ≤ a.toNat <;> simp [h]
  · by_cases h : a.toInt < b.toInt <;> simp [h]
  · by_cases h : a.toInt ≤ b.toInt <;> simp [h]
  · by_cases h : b.toInt < a.toInt <;> simp [h]
  · by_cases h : b.toInt ≤ a.toInt <;> simp [h]

private theorem neg_sub_div_pow (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) :
    2 ^ 64 - 1 - (2 ^ 64 - 1 - x) / 2 ^ k = x / 2 ^ k + (2 ^ 64 - 2 ^ (64 - k)) := by
  have hpow : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by
    rw [← Nat.pow_add, show 64 - k + k = 64 by omega]
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq : x = (x / 2 ^ k) * 2 ^ k + x % 2 ^ k := (Nat.div_add_mod' x (2 ^ k)).symm
  have hrem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hpk
  have hdivLt : x / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpk, ← hpow]; exact hx
  have hge1 : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
  have h1 : (2 ^ (64 - k) - 1 - x / 2 ^ k) * 2 ^ k + (x / 2 ^ k) * 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k := by
    rw [← Nat.add_mul]; congr 1; omega
  have h2 : (2 ^ (64 - k) - 1) * 2 ^ k + 2 ^ k = 2 ^ 64 := by
    rw [hpow, ← Nat.succ_mul]
    congr 1; omega
  have hcompl : 2 ^ 64 - 1 - x = (2 ^ k - 1 - x % 2 ^ k) + (2 ^ (64 - k) - 1 - x / 2 ^ k) * 2 ^ k := by
    omega
  have hdivCompl : (2 ^ 64 - 1 - x) / 2 ^ k = 2 ^ (64 - k) - 1 - x / 2 ^ k := by
    rw [hcompl, Nat.add_mul_div_right _ _ hpk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hpowLe : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have hge1' : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
  rw [hdivCompl]
  clear h1 h2 hcompl hdivCompl hq hpow hpk hrem hx hk
  generalize 2 ^ (64 - k) = P at hdivLt hpowLe hge1' ⊢
  generalize x / 2 ^ k = q at hdivLt ⊢
  omega

theorem wshiftOp_matches_weld (op : WShiftOp) (a : Word64) (k : Nat) (hk : k < 64) :
    (WShiftOp.eval op a k).toNat = PShift.eval (wshiftToWeld op) a.toNat k := by
  cases op with
  | lsl =>
    simp only [WShiftOp.eval, wshiftToWeld, PShift.eval, w64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  | lsr =>
    simp only [WShiftOp.eval, wshiftToWeld, PShift.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  | asr =>
    simp only [WShiftOp.eval, wshiftToWeld, PShift.eval, w64, BitVec.toNat_sshiftRight]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hmsb : a.msb = decide (2 ^ 63 ≤ a.toNat) := BitVec.msb_eq_decide a
    by_cases hsign : a.toNat < 2 ^ 63
    · have hm : a.msb = false := by rw [hmsb]; simp; omega
      simp [hsign, hm, Nat.shiftRight_eq_div_pow]
    · have hm : a.msb = true := by rw [hmsb]; simp; omega
      simp only [hsign, hm, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      rw [neg_sub_div_pow a.toNat k ha hk]
      have hdiv : a.toNat / 2 ^ k < 2 ^ (64 - k) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, show 64 - k + k = 64 by omega]
        exact ha
      have hpowLe : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]

/-- Every `WVal.w64` maps to `Weld.Val.w`. -/
def wvalToWeld (w : Word64) : Val := .w w.toNat

private theorem getWVal_toWeld (ins : List Word64) (vals : List (List Word64)) (p : WPort) :
    (getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) p).map (fun v => Val.w v.asWord64.toNat) =
    getV (ins.map wvalToWeld) (vals.map (·.map wvalToWeld)) (wportToWeld p) := by
  cases p with
  | inp i =>
    simp only [getWVal, getV, wportToWeld, List.getElem?_map, Option.map_map]
    rfl
  | out n k =>
    simp only [getWVal, getV, wportToWeld, List.getElem?_map]
    cases h : vals[n]? with
    | none => rfl
    | some row =>
      simp only [Option.map_some, bind, Option.bind, List.getElem?_map, Option.map_map]
      rfl

private theorem mapM_getWVal_word64 (ins : List Word64) (vals : List (List Word64)) (ps : List WPort) :
    ∀ res, ps.mapM (getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64))) = some res →
      ∃ ws : List Word64, res = ws.map WVal.w64 ∧
        (ps.map wportToWeld).mapM (getV (ins.map wvalToWeld) (vals.map (·.map wvalToWeld))) =
          some (ws.map wvalToWeld) := by
  induction ps with
  | nil =>
    intro res h
    simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    intro res h
    simp only [List.mapM_cons, bind, Option.bind] at h
    have hget := getWVal_toWeld ins vals p
    cases hp : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) p with
    | none => rw [hp] at h; cases h
    | some v =>
      have hv_w64 : ∃ w : Word64, v = WVal.w64 w := by
        cases p with
        | inp i =>
          simp only [getWVal, List.getElem?_map] at hp
          cases hi : ins[i]? with
          | none => rw [hi] at hp; cases hp
          | some w => rw [hi] at hp; cases hp; exact ⟨w, rfl⟩
        | out n k =>
          simp only [getWVal, List.getElem?_map, bind, Option.bind] at hp
          cases hn : vals[n]? with
          | none => rw [hn] at hp; cases hp
          | some row =>
            rw [hn] at hp
            simp only [Option.map_some, List.getElem?_map] at hp
            cases hk : row[k]? with
            | none => rw [hk] at hp; cases hp
            | some w => rw [hk] at hp; cases hp; exact ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := hv_w64
      rw [hp] at h hget
      cases hps : ps.mapM (getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64))) with
      | none => rw [hps] at h; cases h
      | some rest =>
        rw [hps] at h
        simp only [Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨ws, rfl, hrest⟩ := ih rest hps
        refine ⟨w :: ws, rfl, ?_⟩
        simp only [List.map_cons, List.mapM_cons, bind, Option.bind]
        rw [← hget, hrest]
        rfl

private theorem iterateW_toWeld
    (body : WRegion) (wb : Region)
    (hbody : ∀ (ins : List Word64) (st : WExecState) (outs : List WVal) (st' : WExecState),
      body.eval (ins.map WVal.w64) st true = some (outs, st') →
      st' = st ∧ ∃ outWs : List Word64, outs = outWs.map WVal.w64 ∧
        wb.eval (ins.map wvalToWeld) = some (outWs.map wvalToWeld)) :
    ∀ (n : Nat) (xs : List Word64) (st : WExecState) (outs : List WVal) (st' : WExecState),
      iterateW (fun vs s => body.eval vs s true) n (xs.map WVal.w64) st = some (outs, st') →
      st' = st ∧ ∃ outWs : List Word64, outs = outWs.map WVal.w64 ∧
        iterateO wb.eval n (xs.map wvalToWeld) = some (outWs.map wvalToWeld)
  | 0, xs, st, outs, st', h => by
    simp only [iterateW, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, xs, rfl, rfl⟩
  | n + 1, xs, st, outs, st', h => by
    simp only [iterateW] at h
    cases h1 : body.eval (xs.map WVal.w64) st true with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨hst1, midWs, hmid, hwb1⟩ := hbody xs st p.1 p.2 h1
      rw [hst1, hmid] at h
      obtain ⟨hst2, outWs, hout, hwb2⟩ := iterateW_toWeld body wb hbody n midWs st outs st' h
      refine ⟨hst2, outWs, hout, ?_⟩
      simp only [iterateO, bind, Option.bind, hwb1, hwb2]

private theorem mapM_sort_len (ins : List WRegSort) (tys : List Ty)
    (h : ins.mapM sortToTy = .ok tys) : tys.length = ins.length := by
  induction ins generalizing tys with
  | nil => simp [Pure.pure, Except.pure] at h; cases h; rfl
  | cons s ss ih =>
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hs : sortToTy s with
    | error e => rw [hs] at h; cases h
    | ok t =>
      rw [hs] at h
      cases h2 : ss.mapM sortToTy with
      | error e => rw [h2] at h; cases h
      | ok ts =>
        rw [h2] at h; cases h
        simp [ih ts h2]

mutual
/-- Soundness of lowering pure `WRegion` to `Weld.Region`:
Whenever `wregionToWeldRegion r = .ok wr`, evaluating `r` on exact 64-bit word inputs `ins`
produces outputs `outs` (with unchanged execution state) whose `Val.w` projections equal
`wr.eval (ins.map wvalToWeld)`. -/
theorem wregionToWeldRegion_sound :
    ∀ (r : WRegion) (wr : Region),
      wregionToWeldRegion r = .ok wr →
      ∀ (ins : List Word64) (st : WExecState) (outs : List WVal) (st' : WExecState),
        r.eval (ins.map WVal.w64) st true = some (outs, st') →
        st' = st ∧ ∃ (outWs : List Word64),
          outs = outWs.map WVal.w64 ∧
          wr.eval (ins.map wvalToWeld) = some (outWs.map wvalToWeld)
  | .mk sIns nodes rOuts, wr, hok, ins, st, outs, st', hev => by
    unfold wregionToWeldRegion at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    cases htys : sIns.mapM sortToTy with
    | error e => rw [htys] at hok; cases hok
    | ok tys =>
      rw [htys] at hok
      cases hwns : nodes.mapM wnodeToWeld with
      | error e => rw [hwns] at hok; cases hok
      | ok wns =>
        rw [hwns] at hok; cases hok
        unfold WRegion.eval at hev
        have hlen := mapM_sort_len sIns tys htys
        split at hev
        · rename_i hlenIn
          cases h1 : evalWNodes nodes (ins.map WVal.w64) [] st true with
          | none => rw [h1] at hev; cases hev
          | some p =>
            rw [h1] at hev; dsimp only at hev
            cases h2 : rOuts.mapM (getWVal (ins.map WVal.w64) p.1) with
            | none => rw [h2] at hev; cases hev
            | some rs =>
              rw [h2] at hev; cases hev
              have hnil : ([] : List (List WVal)) = ([] : List (List Word64)).map (·.map WVal.w64) := rfl
              rw [hnil] at h1
              obtain ⟨hst', valsW, hvalsW, hwnEval⟩ :=
                evalWNodes_toWeld nodes wns hwns ins [] st p.1 p.2 h1
              rw [hvalsW] at h2
              obtain ⟨outWs, rfl, houtEval⟩ := mapM_getWVal_word64 ins valsW rOuts outs h2
              refine ⟨hst', outWs, rfl, ?_⟩
              unfold Region.eval
              have hlenW : (ins.map wvalToWeld).length = tys.length := by
                simp only [List.length_map] at hlenIn ⊢; omega
              simp only [hlenW, ↓reduceIte, bind, Option.bind]
              simp only [List.map_nil] at hwnEval
              rw [hwnEval]
              exact houtEval
        · cases hev

theorem evalWNodes_toWeld :
    ∀ (ns : List WNode) (wns : List Node),
      ns.mapM wnodeToWeld = .ok wns →
      ∀ (ins : List Word64) (vals : List (List Word64)) (st : WExecState)
        (vals' : List (List WVal)) (st' : WExecState),
        evalWNodes ns (ins.map WVal.w64) (vals.map (·.map WVal.w64)) st true = some (vals', st') →
        st' = st ∧ ∃ (valsW : List (List Word64)),
          vals' = valsW.map (·.map WVal.w64) ∧
          evalNodes wns (ins.map wvalToWeld) (vals.map (·.map wvalToWeld)) =
            some (valsW.map (·.map wvalToWeld))
  | [], wns, hok, _, vals, st, vals', st', hev => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    simp only [evalWNodes, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨rfl, vals, rfl, rfl⟩
  | n :: ns, wns, hok, ins, vals, st, vals', st', hev => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hok
    cases hwn : wnodeToWeld n with
    | error e => rw [hwn] at hok; cases hok
    | ok wn =>
      rw [hwn] at hok
      cases hwns : ns.mapM wnodeToWeld with
      | error e => rw [hwns] at hok; cases hok
      | ok rest =>
        rw [hwns] at hok; cases hok
        simp only [evalWNodes] at hev
        cases h1 : evalWNode n (ins.map WVal.w64) (vals.map (·.map WVal.w64)) st true with
        | none => rw [h1] at hev; cases hev
        | some p =>
          rw [h1] at hev
          dsimp only at hev
          obtain ⟨hst1, oW, hoW, hwnEv⟩ := evalWNode_toWeld n wn hwn ins vals st p.1 p.2 h1
          rw [hst1, hoW] at hev
          have happ : vals.map (·.map WVal.w64) ++ [oW.map WVal.w64] =
              (vals ++ [oW]).map (·.map WVal.w64) := by simp
          rw [happ] at hev
          obtain ⟨hst2, valsW, hvalsW, hrestEv⟩ :=
            evalWNodes_toWeld ns rest hwns ins (vals ++ [oW]) st vals' st' hev
          refine ⟨hst2, valsW, hvalsW, ?_⟩
          simp only [evalNodes, bind, Option.bind, hwnEv]
          simpa using hrestEv

theorem evalWNode_toWeld :
    ∀ (n : WNode) (wn : Node),
      wnodeToWeld n = .ok wn →
      ∀ (ins : List Word64) (vals : List (List Word64)) (st : WExecState)
        (outs : List WVal) (st' : WExecState),
        evalWNode n (ins.map WVal.w64) (vals.map (·.map WVal.w64)) st true = some (outs, st') →
        st' = st ∧ ∃ (outWs : List Word64),
          outs = outWs.map WVal.w64 ∧
          evalNode wn (ins.map wvalToWeld) (vals.map (·.map wvalToWeld)) =
            some (outWs.map wvalToWeld)
  | .const64 c, wn, hok, _, _, st, outs, st', hev => by
    simp only [wnodeToWeld, Except.ok.injEq] at hok; subst hok
    simp only [evalWNode, Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩
    exact ⟨rfl, [c], rfl, rfl⟩
  | .binOp op a b, wn, hok, ins, vals, st, outs, st', hev => by
    simp only [wnodeToWeld, Except.ok.injEq] at hok; subst hok
    simp only [evalWNode] at hev
    have hga := getWVal_toWeld ins vals a
    have hgb := getWVal_toWeld ins vals b
    cases ha : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) a with
    | none => simp [ha] at hev
    | some va =>
      cases hb : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) b with
      | none => simp [ha, hb] at hev
      | some vb =>
        simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        rw [ha] at hga; rw [hb] at hgb
        refine ⟨rfl, [op.eval va.asWord64 vb.asWord64], rfl, ?_⟩
        simp only [evalNode, bind, Option.bind, Pure.pure, ← hga, ← hgb,
          Option.map_some, Val.asWord, wvalToWeld, List.map_cons, List.map_nil]
        rw [wbinOp_matches_weld]
  | .cmpOp op a b, wn, hok, ins, vals, st, outs, st', hev => by
    simp only [wnodeToWeld, Except.ok.injEq] at hok; subst hok
    simp only [evalWNode] at hev
    have hga := getWVal_toWeld ins vals a
    have hgb := getWVal_toWeld ins vals b
    cases ha : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) a with
    | none => simp [ha] at hev
    | some va =>
      cases hb : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) b with
      | none => simp [ha, hb] at hev
      | some vb =>
        simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        rw [ha] at hga; rw [hb] at hgb
        refine ⟨rfl, [if op.eval va.asWord64 vb.asWord64 then 1#64 else 0#64], rfl, ?_⟩
        have hcmp := wcmpOp_matches_weld op va.asWord64 vb.asWord64
        have hbit : (if op.eval va.asWord64 vb.asWord64 then (1#64 : Word64) else 0#64).toNat =
            if op.eval va.asWord64 vb.asWord64 then 1 else 0 := by
          cases op.eval va.asWord64 vb.asWord64 <;> rfl
        cases op <;>
          simp only [wcmpToWeld, evalNode, bind, Option.bind, Pure.pure, ← hga, ← hgb,
            Option.map_some, Val.asWord, wvalToWeld, List.map_cons, List.map_nil, WOp.eval] <;>
          (rw [hbit, hcmp])
  | .shiftConst op a k, wn, hok, ins, vals, st, outs, st', hev => by
    simp only [wnodeToWeld, Except.ok.injEq] at hok; subst hok
    simp only [evalWNode] at hev
    have hga := getWVal_toWeld ins vals a
    cases ha : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) a with
    | none => simp [ha] at hev
    | some va =>
      simp only [ha] at hev
      by_cases hk : k < 64
      · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        rw [ha] at hga
        refine ⟨rfl, [op.eval va.asWord64 k], rfl, ?_⟩
        simp only [evalNode, bind, Option.bind, Pure.pure, ← hga, Option.map_some,
          Val.asWord, hk, ↓reduceIte, wvalToWeld, List.map_cons, List.map_nil]
        rw [wshiftOp_matches_weld op va.asWord64 k hk]
      · simp [hk] at hev
  | .gamma pred args t e, wn, hok, ins, vals, st, outs, st', hev => by
    simp only [wnodeToWeld, bind, Except.bind, pure, Except.pure] at hok
    cases ht : wregionToWeldRegion t with
    | error err => rw [ht] at hok; cases hok
    | ok wt =>
      rw [ht] at hok
      cases he : wregionToWeldRegion e with
      | error err => rw [he] at hok; cases hok
      | ok we =>
        rw [he] at hok; cases hok
        simp only [evalWNode] at hev
        have hgp := getWVal_toWeld ins vals pred
        cases hp : getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64)) pred with
        | none => simp [hp] at hev
        | some vp =>
          cases ha : args.mapM (getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64))) with
          | none => simp [hp, ha] at hev
          | some av =>
            simp only [hp, ha] at hev
            rw [hp] at hgp
            obtain ⟨argWs, rfl, hargEval⟩ := mapM_getWVal_word64 ins vals args av ha
            by_cases h0 : vp.asWord64 = 0#64
            · have hnz : (vp.asWord64 != 0#64) = false := by simp [h0]
              simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hev
              have hzNat : vp.asWord64.toNat = 0 := by rw [h0]; rfl
              obtain ⟨hst', outWs, hout, hwe⟩ := wregionToWeldRegion_sound e we he argWs st outs st' hev
              refine ⟨hst', outWs, hout, ?_⟩
              simp only [evalNode, bind, Option.bind, ← hgp, Option.map_some, hargEval,
                Val.asWord, hzNat, ne_eq, not_true_eq_false, ↓reduceIte, hwe]
            · have hnz : (vp.asWord64 != 0#64) = true := by simp [bne_iff_ne, h0]
              simp only [hnz, ↓reduceIte] at hev
              have hnzNat : vp.asWord64.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
              obtain ⟨hst', outWs, hout, hwt⟩ := wregionToWeldRegion_sound t wt ht argWs st outs st' hev
              refine ⟨hst', outWs, hout, ?_⟩
              simp only [evalNode, bind, Option.bind, ← hgp, Option.map_some, hargEval,
                Val.asWord, hnzNat, ne_eq, not_false_eq_true, ↓reduceIte, hwt]
  | .theta bound args body, wn, hok, ins, vals, st, outs, st', hev => by
    simp only [wnodeToWeld, bind, Except.bind, pure, Except.pure] at hok
    cases hb : wregionToWeldRegion body with
    | error err => rw [hb] at hok; cases hok
    | ok wb =>
      rw [hb] at hok; cases hok
      simp only [evalWNode] at hev
      cases ha : args.mapM (getWVal (ins.map WVal.w64) (vals.map (·.map WVal.w64))) with
      | none => simp [ha] at hev
      | some av =>
        simp only [ha] at hev
        obtain ⟨argWs, rfl, hargEval⟩ := mapM_getWVal_word64 ins vals args av ha
        obtain ⟨hst', outWs, hout, hiter⟩ := iterateW_toWeld body wb
          (fun xs s os s' h => wregionToWeldRegion_sound body wb hb xs s os s' h)
          bound argWs st outs st' hev
        refine ⟨hst', outWs, hout, ?_⟩
        simp only [evalNode, bind, Option.bind, hargEval, hiter]
  | .assertNz _, _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
  | .angelicWitness .., _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
  | .ramLoad .., _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
  | .ramStore .., _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
  | .shoutRead .., _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
  | .coprocCall .., _, hok, _, _, _, _, _, _ => by simp [wnodeToWeld] at hok
end

end Dsig.Compiler.WRegion
