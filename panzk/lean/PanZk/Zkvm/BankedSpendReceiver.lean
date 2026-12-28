-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Pool.PoolBanked
import Dsig.Crypto.UniformShippedInstances
import Dsig.Verifier.WordRowsSpec
import Dsig.Piop.TwistMultilinear

/-!
# The registered Pool5 D12 child

The recorder loads the banked SLBC directly. It splits the flat linear
rows off and expands each block at its placed row indices. No word
elimination pass intervenes. The only public slice starts at word zero.
The parent additionally compares the four context words with words 33–36.

Registration is checked independently of receipts. A receipt gives a
particular replay and opening. The alternatives below localize the remaining
obligations at that replay. The counting lemmas concern fixed tables.
-/

namespace PanZk.Zkvm.BankedSpendReceiver

open Dsig.Compiler.SlabCircuit Dsig.Verifier.WordRowsSpec
open Dsig.BinField Dsig.Spine
open Dsig.Crypto.UniformShippedInstances
open PanZk.Pool.Pool5Spend (pool5SpendCircuit)
open PanZk.Pool.PoolBanked (pool5SpendBanked pool5SpendBanked_sat bankTrace bankTrace_complete layoutChecked)
open PanZk.Keccak.BankedForm (layoutOf bankStride)
open TransparentMachine (Child describes IsProof)
open TransparentHiding (Circuit Rows)
open TransparentRun (Streams)
open TransparentHidingSpec TransparentHidingOpeningSpec TransparentHidingSound

set_option autoImplicit false

abbrev W := BitVec 64
abbrev TableWords := Nat → GF2_64
abbrev Trace := Nat → W
abbrev PlacedRows := List (Nat × SlabAndRow)

def plan : BinPcsShape := Dsig.Crypto.UniformMachineSpend.machineSpend.shape
def spend := pool5SpendBanked 12

/-! ## The two lists written by WordSystem::machine_rows -/

def linear (r : SlabAndRow) := (rowOf r).linear

def linearRow (r : SlabAndRow) : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, r.c⟩

private theorem zero_side {a : SlabLin} (h : (sideOf a).isZero = true) (w : Trace) :
    a.eval w = 0#64 := by
  simp [Side.isZero, sideOf] at h
  rw [SlabLin.eval, h.2, List.foldl_nil]
  exact BitVec.eq_of_toNat_eq h.1

theorem linear_iff {r : SlabAndRow} (h : linear r = true) (w : Trace) :
    (linearRow r).Sat w ↔ r.Sat w := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp [SlabAndRow.Sat, linearRow, zero_side (a := r.a) h w,
      show SlabLin.zero.eval w = 0#64 from rfl]
  · simp [SlabAndRow.Sat, linearRow, zero_side (a := r.b) h w,
      show SlabLin.zero.eval w = 0#64 from rfl]

private def location (sys : WordSys) (k : Kind) : Placed :=
  (sys.placed.find? fun p => decide (p.kind = k)).getD ⟨k, 0, 0, 0⟩

def numbered (rs : List SlabAndRow) (f : Nat → Nat) : PlacedRows :=
  rs.zipIdx.map fun x => (f x.2, x.1)

def blockIndex (b : UniformRowBlock) (p : Placed) (j : Nat) : Nat :=
  let n := b.templateAndRows.length
  p.base + j / n * 2 ^ p.tv + j % n

def blockRows (b : UniformRowBlock) (p : Placed) : PlacedRows :=
  numbered b.unrollAnd (blockIndex b p)

def products (B : SlabCircuit) : PlacedRows :=
  let sys := B.wordSys.splitLin.1
  let bs := B.blocks.zipIdx.flatMap fun x => blockRows x.1 (location sys (.block x.2))
  bs.mergeSort (fun a b => decide (a.1 ≤ b.1)) ++
    numbered (B.andRows.filter fun r => !linear r) ((location sys .flat).base + ·)

def linears (B : SlabCircuit) : PlacedRows :=
  numbered ((B.andRows.filter linear).map linearRow) id

private theorem numbered_mem {rs : List SlabAndRow} {r : SlabAndRow} (h : r ∈ rs)
    (f : Nat → Nat) : ∃ i, (i, r) ∈ numbered rs f := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
  exact ⟨f i, List.mem_map.mpr ⟨(r, i), List.mem_zipIdx_iff_getElem?.mpr
    ((List.getElem?_eq_getElem hi).trans (congrArg some eq)), rfl⟩⟩

private theorem numbered_back {rs : List SlabAndRow} {f : Nat → Nat} {i : Nat} {r : SlabAndRow}
    (h : (i, r) ∈ numbered rs f) : r ∈ rs := by
  obtain ⟨⟨a, j⟩, hj, e⟩ := List.mem_map.mp h
  cases e
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)

/-- Every block instance stays in the product system. A zero operand on a
flat row discards just that product, preserving its C side. -/
theorem split_iff (B : SlabCircuit) (w : Trace) :
    (∀ r ∈ B.allAndRows, r.Sat w) ↔
    (∀ x ∈ products B, x.2.Sat w) ∧ (∀ x ∈ linears B, x.2.Sat w) := by
  simp only [products, linears, SlabCircuit.allAndRows, List.mem_append,
    (List.mergeSort_perm _ _).mem_iff]
  constructor
  · intro sat
    constructor
    · rintro ⟨i,r⟩ (h | h)
      · obtain ⟨⟨b,k⟩, hb, hr⟩ := List.mem_flatMap.mp h
        exact sat r (.inl (List.mem_flatMap.mpr ⟨b,
          List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hb),
          numbered_back (f := blockIndex b (location B.wordSys.splitLin.1 (.block k))) hr⟩))
      · exact sat r (.inr (List.mem_filter.mp (numbered_back h)).1)
    · rintro ⟨i,r⟩ h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (numbered_back h)
      obtain ⟨ha, hl⟩ := List.mem_filter.mp ha
      exact (linear_iff hl w).mpr (sat _ (.inr ha))
  · rintro ⟨prod, lin⟩ r (h | h)
    · obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp h
      obtain ⟨k, hk, eq⟩ := List.getElem_of_mem hb
      have mem : (b,k) ∈ B.blocks.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem hk).trans (congrArg some eq))
      have ex (p : Placed) : ∃ i, (i,r) ∈ blockRows b p := numbered_mem hr (blockIndex b p)
      obtain ⟨i, hi⟩ := ex (location B.wordSys.splitLin.1 (.block k))
      exact prod (i,r) (.inl (List.mem_flatMap.mpr ⟨(b,k), mem, hi⟩))
    · by_cases hl : linear r = true
      · have mem := List.mem_map_of_mem (f := linearRow) (List.mem_filter.mpr ⟨h, hl⟩)
        obtain ⟨i, hi⟩ := numbered_mem mem id
        exact (linear_iff hl w).mp (lin (i,linearRow r) hi)
      · have mem : r ∈ B.andRows.filter (fun a => !linear a) := List.mem_filter.mpr ⟨h, by simp [hl]⟩
        obtain ⟨i, hi⟩ := numbered_mem mem ((location B.wordSys.splitLin.1 .flat).base + ·)
        exact prod (i,r) (.inr hi)

def termsOf (x : Nat × SlabAndRow) : List TransparentRows.Term :=
  ((rowOf x.2).entries x.1).map fun e => (e.word, e.op, e.side, e.row)

def constsOf (x : Nat × SlabAndRow) : List TransparentRows.Const :=
  ((rowOf x.2).consts x.1).map fun e => (e.side, e.value, e.row)

def zeroRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.zero⟩

def table (n : Nat) (rs : PlacedRows) : Array SlabAndRow :=
  rs.foldl (fun a x => a.setIfInBounds x.1 x.2) (Array.replicate (2^n) zeroRow)

/-- Match the complete sparse representation in descriptor order, including
constants, packed shifts and holes. Read back each slot to check placement. -/
def rowsOk (rows : Rows) (n : Nat) (rs : PlacedRows) : Bool :=
  let a := table n rs
  decide (rows.vars = n ∧ rows.count = rs.length ∧ rows.terms = rs.flatMap termsOf ∧
    rows.constants = rs.flatMap constsOf) &&
  rs.all fun x => decide (x.1 < 2^n ∧ a.getD x.1 zeroRow = x.2)

theorem rows_match {rows : Rows} {n : Nat} {rs : PlacedRows} (h : rowsOk rows n rs = true) :
    (rows.vars = n ∧ rows.count = rs.length ∧ rows.terms = rs.flatMap termsOf ∧
      rows.constants = rs.flatMap constsOf) ∧
    ∀ x ∈ rs, x.1 < 2^rows.vars ∧ (table rows.vars rs).getD x.1 zeroRow = x.2 := by
  simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [h.1.1]
  exact ⟨⟨rfl, h.1.2⟩, h.2⟩

/-! ## Registration from the recorder and the installed descriptor -/

open Dsig.Spine.UniformZkByteCodec (bankWordIndex PlacedPiece)

def opening : TransparentOpeningPlan.Shape := ⟨[6,2], 7, 5, 45, 20, 6, 2⟩

theorem opening_ok : OpeningShapeOk opening plan :=
  openingShapeOk_of_bool (by decide +kernel)

def bank : Array Nat :=
  ((List.range 573).map fun i => machineSpendPlan.codeIndex (bankWordIndex machineSpendReserved i)).toArray

def codeSlot (i : Nat) : Nat :=
  let p := machineSpendReserved.pieces.find? fun x =>
    decide (x.logWordOff ≤ i ∧ i < x.logWordOff + 2 ^ x.freeVars)
  match p with
  | none => 0
  | some x => machineSpendPlan.codeIndex (x.comWordOff + (i - x.logWordOff))

def logicalSlot (j : Nat) : Option Nat :=
  pieceLogWordOf? machineSpendReserved.pieces (j % 64 * 512 + j / 64)

def readTrace (t : TableWords) : Trace := fun i => BitVec.ofNat 64 (t (codeSlot i)).val

/-- A word outside the spend is supplied by the surrounding commitment. -/
def writeTrace (w : Trace) (other : TableWords) : TableWords := fun j =>
  match logicalSlot j with
  | none => other j
  | some i => ⟨(w i).toNat, (w i).isLt⟩

def slotsOk : Bool :=
  (List.range spend.numWords).all (fun i =>
    decide (codeSlot i < 2^15 ∧ logicalSlot (codeSlot i) = some i)) &&
  (List.range 573).all fun i => decide (logicalSlot (bank.getD i 0) = none)

/-- One 14-bit word axis per piece, with six low bit coordinates.
Compare the entire parsed tiling including the part index and selector. -/
def tilesOk (ts : List TransparentClosing.TSeg) : Bool :=
  match ts with
  | [s] =>
    let ps := machineSpendReserved.pieces
    s.vars == 20 && s.sel == 0 && s.parts == List.replicate ps.length [14] &&
      s.pieces.length == ps.length &&
      (s.pieces.zip ps).zipIdx.all fun ((p, x), i) =>
        p.part == i && p.vars == 6 + x.freeVars && p.sel == x.comWordOff >>> x.freeVars &&
          match p.covers with
          | [.block n off] => n == x.freeVars && off == x.logWordOff
          | _ => false
  | _ => false

def wireOk (c : Circuit) : Bool :=
  c.wiring.bitVars == 20 && c.wiring.segs == [(0,20)] && c.wiring.fixedWords.isEmpty &&
    c.wiring.free.isEmpty && c.wiring.bitsAt == 0 && c.runs == [37] &&
    c.wiring.place.2 == 12 && c.wiring.blocks == [(0,20)] &&
    match c.wiring.slices with
    | [s] => s.start == 0 && s.strideWords == 1 && s.values == List.replicate 37 0
    | _ => false

def pins (c : Circuit) : Bool :=
  decide (c.start = 55 ∧ c.header[54]? = some 37 ∧ c.header[92]? = some 32 ∧
    c.bank = bank ∧ spend.pubIoWords = List.range 37 ∧ spend.mulRows = [] ∧
    spend.allShoutReads = [] ∧ c.linear.count = 1022 ∧ c.prod.count = 11198) &&
  wireOk c && tilesOk c.tiling && slotsOk &&
  rowsOk c.prod 14 (products spend) && rowsOk c.linear 10 (linears spend)

open Dsig.Compiler.SlabCall (rowWords row_sat_congr)

def layout := layoutOf (pool5SpendCircuit 12) bankStride

/-- The body and the first 325 words of each 336-word permutation slot.
Nat subtraction is zero on the body. -/
def live (i : Nat) : Bool :=
  decide (i < spend.numWords ∧ (i - layout.bodyWords) % bankStride < 325)

def bounded : Bool :=
  (List.range (pool5SpendCircuit 12).numWords).all (fun i => live (layout.pos i)) &&
    spend.pubIoWords.all live && spend.allAndRows.all fun r => (rowWords r).all live

/-- The tag and seven digest limbs in the absorbed statement of the
actual SLBC v2. The public part starts at 55 and its length is at 54. -/
def tagDigest : List Nat :=
  let bytes := (encodeSlabCircuitSlbc spend).data.toList
  let digest := Dsig.Emit.turboShake256List bytes 0x22 50
  (Dsig.Verifier.SlabStatement.tagWords ++
    Dsig.Verifier.SlabStatement.bytesWords digest).map UInt64.toNat

private def ascii (s : String) : List Nat :=
  (Dsig.Verifier.SlabStatement.bytesWords s.toUTF8.toList).map UInt64.toNat

/-- The machine recorder selects CanopyPaths in slab_circuit/machine.rs.
At descriptor word seven this adds one to the width tag for merged paths. -/
def canopyDescriptor : List Nat :=
  let ds := machineSpendPlan.descriptorWords
  ds.set 7 (ds.getD 7 0 + 1)

/-- Transcript version, domains, plan, masks, both coprocessors and the
one-segment layout before the statement. The word run takes 107 slots
and the wiring run takes 42. Another 42 go to the final 21 rounds. -/
def frame : List Nat :=
  ascii "dsig/w1" ++ [36] ++ ascii "dsig-slab/slab-circuit/transcript/v1" ++
  [28] ++ ascii "dsig-spine/zk/pcs/uniform/v1" ++ canopyDescriptor ++
  [16, 6, 191, 2, 1, 1, 106, 1, 1, 41, 20, 1, 5] ++ ascii "words" ++ [20, 0, 0]

def headerOk (c : Circuit) : Bool :=
  decide (c.header[41]? = some 440 ∧ (c.header.drop 42).take 12 = tagDigest ∧
    c.header.take 41 = frame ∧ c.header[97]? = some Dsig.Spine.UniformZkByteCodec.BinZkProfile.common128.id)

def openingWords (sh : TransparentOpeningPlan.Shape) : List Nat :=
  [sh.final, sh.rate, sh.queries, sh.grind, sh.canopy, sh.dig] ++ sh.folds

def tiesOk (c : Circuit) (child : Child) : Bool :=
  (List.range 37).all fun i => decide ((55 + i, (circuitRunAt c).wire.a + 14 + i) ∈ child.wiring)

/-- Check the circuit parsed by the recorder's reader against the
Common128 shape and compare the resulting program with the installed
descriptor. The parent still has to check its name. -/
def register (D : List W) (c : Circuit) : Option Child :=
  if circuitWfBool c && c.publicWords == 37 && c.contextBytes == 32 &&
      openingWords c.sh == openingWords opening && pins c && bounded && headerOk c then
    match hidingChild c with
    | none => none
    | some child => if describes D child && tiesOk c child then some child else none
  else none

structure Registered (D : List W) (c : Circuit) (child : Child) : Prop where
  desc : describes D child = true
  ties : tiesOk c child = true
  hc : HidingChildOf c child
  wf : CircuitWf c
  shape : c.sh = opening
  pub : c.publicWords = 37
  ctx : c.contextBytes = 32
  checked : pins c = true
  bounds : bounded = true
  digest : headerOk c = true

variable {D pub ctx : List W} {c : Circuit} {child : Child} {S : Streams}

private theorem shape_eq {s t : TransparentOpeningPlan.Shape} (h : openingWords s = openingWords t) :
    s = t := by
  cases s; cases t
  simp [openingWords] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem registered_of_register (h : register D c = some child) : Registered D c child := by
  unfold register at h
  split at h
  · rename_i ok
    split at h
    · cases h
    · rename_i a hc
      split at h
      · rename_i desc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        rw [Bool.and_eq_true] at desc
        exact ⟨desc.1, desc.2, hidingChild_spec hc, circuitWf_of_bool ok.1.1.1.1.1.1, shape_eq ok.1.1.1.2,
          ok.1.1.1.1.1.2, ok.1.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩
      · cases h
  · cases h

theorem Registered.sh (reg : Registered D c child) : OpeningShapeOk c.sh plan := by rw [reg.shape]; exact opening_ok

theorem Registered.len (reg : Registered D c child) : child.stated.length = 41 := by
  rw [reg.hc.stated]
  simp [TransparentHiding.Circuit.stated, TransparentHiding.Circuit.contextWords, reg.pub, reg.ctx]

theorem Registered.bank_at (reg : Registered D c child) (i : Nat) (hi : i < 573) :
    c.bank[i]? = some (if i < 448 then (64+i)*64 else (64+(i-448))*64+1) := by
  have h := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.1.1.1.2.2.2.1]
  simp only [bank, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, (machineSpend_bank_indices i hi).2]

theorem Registered.read_write (reg : Registered D c child) (w : Trace) (other : TableWords)
    (i : Nat) (hi : i < spend.numWords) : readTrace (writeTrace w other) i = w i := by
  have h := reg.checked
  simp only [pins, slotsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  simp [readTrace, writeTrace, (h.1.1.2.1 i hi).2]

/-- Code-order insertion leaves all three limbs of every hiding pad alone,
including pad 149 which crosses the boundary at limb 448. -/
theorem Registered.write_pads (reg : Registered D c child) (w : Trace) (other : TableWords)
    (i : Nat) (hi : i < 191) :
    padsOfTable c.bank (writeTrace w other) i = padsOfTable c.bank other i := by
  have h := reg.checked
  simp only [pins, slotsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have free := h.1.1.2.2
  rw [h.1.1.1.1.1.2.2.2.1]
  simp only [padsOfTable, writeTrace, free (3*i) (by omega), free (3*i+1) (by omega),
    free (3*i+2) (by omega)]

/-! ## Statement, bit wires, context and repeated wiring header -/

theorem Registered.start (reg : Registered D c child) : c.start = 55 := by
  have h := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem Registered.stated (reg : Registered D c child) :
    c.stated = List.range' 55 37 ++ List.range' 93 4 := by
  unfold TransparentHiding.Circuit.stated TransparentHiding.Circuit.context
    TransparentHiding.Circuit.contextWords
  rw [reg.start, reg.pub, reg.ctx]

/-- The header of the replay binds the SLBC digest as well as both lengths. -/
theorem Registered.binding (reg : Registered D c child) {stmt : List Nat}
    (hv : HidingVerified c plan stmt S) :
    S 0 41 = 440#64 ∧ S 0 54 = 37#64 ∧ S 0 92 = 32#64 ∧
    ∀ i < 12, some (S 0 (42+i)) = tagDigest[i]?.map (BitVec.ofNat 64) := by
  have len := reg.wf.headerLen
  rw [reg.start, reg.pub, TransparentHiding.Circuit.contextWords, reg.ctx] at len
  have atWord (i : Nat) (hi : i < 55 ∨ i = 92) :
      some (S 0 i) = c.header[i]?.map (BitVec.ofNat 64) := by
    have lt : i < c.header.length := by omega
    have outside : i ∉ c.stated := by
      rw [reg.stated, List.mem_append, List.mem_range'_1, List.mem_range'_1]
      omega
    rw [List.getElem?_eq_getElem lt, Option.map_some, hv.header i lt (by simp [outside, show ¬ i ≥ c.header.length - 4 by omega])]
  have hd := reg.digest
  simp only [headerOk, decide_eq_true_eq] at hd
  have p := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at p
  have abi := p.1.1.1.1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := atWord 41 (by decide)
    rw [hd.1] at h
    exact Option.some.inj h
  · have h := atWord 54 (by decide)
    rw [abi.2.1] at h
    exact Option.some.inj h
  · have h := atWord 92 (by decide)
    rw [abi.2.2.1] at h
    exact Option.some.inj h
  · intro i hi
    rw [← hd.2.1, List.getElem?_take_of_lt hi, List.getElem?_drop]
    exact atWord _ (by omega)

theorem Registered.words (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    (∀ j (hj : j < pub.length), S 0 (55 + j) = pub[j] ∧
      wordBitsVals S (64*j) 64 = (List.range 64).map fun b =>
        TransparentClosingSpec.bitc (F := bin192) (pub[j].toNat.testBit b)) ∧
    ∀ j, j < 4 → S 0 (93 + j) = S 0 (88 + j) := by
  have eq := hv.statement
  rw [reg.stated] at eq
  have head (j : Nat) (hj : j < pub.length) : S 0 (55+j) = pub[j] := by
    have e := congrArg (fun l => l[j]?) eq
    rw [List.getElem?_map, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
      List.getElem?_map, List.getElem?_append_left (by simpa [hlen] using hj),
      List.getElem?_range' (by omega)] at e
    simp only [Option.map_some, Option.some.injEq, Nat.one_mul] at e
    exact BitVec.eq_of_toNat_eq e.symm
  refine ⟨fun j hj => ⟨head j hj, ?_⟩, fun j hj => ?_⟩
  · rw [hv.publicBits j (by rw [reg.pub]; omega), reg.start, head j hj]
  · have e := congrArg (fun l => l[37+j]?) eq
    rw [List.getElem?_map, List.getElem?_append_right (by omega), hlen,
      List.getElem?_map, List.getElem?_append_right (by simp), List.length_range',
      Nat.add_sub_cancel_left, repeatCtx, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_range' hj] at e
    simp only [Option.map_some, Option.some.injEq, Nat.one_mul] at e
    rw [show 88 + j = 55 + (33 + j) by omega, head _ (by omega)]
    exact BitVec.eq_of_toNat_eq e.symm

theorem Registered.wiring_words (reg : Registered D c child) (hp : IsProof child S)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    ∀ j (hj : j < pub.length), S 0 ((circuitRunAt c).wire.a + 14 + j) = pub[j] := by
  have h := reg.ties
  simp only [tiesOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro j hj
  exact (hp.wiring _ _ (h j (by omega))).symm.trans ((reg.words hv hlen repeatCtx).1 j hj).1

/-! ## The three tests at their own drawn points -/

open Dsig.Piop (LawfulIntegralDomain)
open Dsig.Piop.CommRingOps (zero one)
open Dsig.Piop.Twist (bitVal tuples mle_zero_count)
abbrev E := bin192.E

def bits (w : Trace) (x : Nat) : E := bitVal ((w (x / 64)).getLsbD (x % 64))

def residual (r : SlabAndRow) (w : Trace) : W :=
  (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w

def defects (n : Nat) (rs : PlacedRows) (w : Trace) : Nat → E :=
  bits fun i => residual ((table n rs).getD i zeroRow) w

def mismatch (pub : List W) (w : Trace) : Nat → E :=
  bits fun i => if i < 37 then w i ^^^ pub.getD i 0#64 else 0#64

def Nonzero (f : Nat → E) (n : Nat) := ∃ x, x < 2^n ∧ f x ≠ zero

private theorem words_zero {w : Trace} {n i : Nat} (h : ¬ Nonzero (bits w) (n+6))
    (hi : i < 2^n) : w i = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_zero]
  apply Bool.eq_false_iff.mpr
  intro bit
  apply h
  refine ⟨64*i+j, by rw [Nat.pow_add]; omega, ?_⟩
  rw [bits, show (64*i+j)/64 = i by omega, show (64*i+j)%64 = j by omega, bit]
  exact (LawfulIntegralDomain.zero_ne_one (R := E)).symm

private theorem rows_hold {rows : Rows} {n : Nat} {rs : PlacedRows} {w : Trace}
    (ok : rowsOk rows n rs = true) (good : ¬ Nonzero (defects n rs w) (n+6)) :
    ∀ x ∈ rs, x.2.Sat w := by
  obtain ⟨⟨e, _⟩, slots⟩ := rows_match ok
  rw [e] at slots
  intro x hx
  have h := words_zero good (slots x hx).1
  rw [(slots x hx).2] at h
  exact h

theorem Registered.of_tests (reg : Registered D c child) (w : Trace)
    (len : pub.length = 37)
    (prod : ¬ Nonzero (defects 14 (products spend) w) 20)
    (lin : ¬ Nonzero (defects 10 (linears spend) w) 16)
    (wire : ¬ Nonzero (mismatch pub w) 12) : spend.Sat pub w := by
  have h := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, io, mul, reads, _⟩, _⟩, _⟩, _⟩, p⟩, l⟩ := h
  rw [Dsig.Compiler.SlabGadgets.sat_iff_pubIo, io, mul, reads]
  refine ⟨?_, (split_iff spend w).mpr ⟨rows_hold p prod, rows_hold l lin⟩,
    by simp, by simp⟩
  apply List.ext_getElem (by simp [len])
  intro j hj _
  have j37 : j < 37 := by omega
  have z := words_zero (n := 6) wire (i := j) (by omega)
  rw [ite_eq_left j37, BitVec.xor_eq_zero_iff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some] at z
  rw [List.getElem_map, List.getElem_range, z]

/-- A nonzero bit table vanishing at the specified point. -/
def Miss (f : Nat → E) (z : List E) : Prop :=
  Nonzero f z.length ∧ Dsig.Piop.Twist.mle f z = zero

theorem miss_count {f : Nat → E} {z : List E} (h : Miss f z) :
    ((tuples bin192.elems z.length).filter fun r =>
      decide (Dsig.Piop.Twist.mle f r = zero)).length * 2^192 ≤ z.length * (2^192)^z.length := by
  have bound := mle_zero_count bin192.elems bin192.nodup_elems f z.length h.1
  rw [bin192.length_elems] at bound
  exact bound

/-! ## From one machine replay to the remaining alternatives -/

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

def publicBits (pub : List W) : List (List E) :=
  pub.map fun w => (List.range 64).map fun b =>
    TransparentClosingSpec.bitc (F := bin192) (w.toNat.testBit b)

theorem Registered.bits_eq (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    ((List.range c.publicWords).map fun j => wordBitsVals S (64*j) 64) = publicBits pub := by
  unfold publicBits
  apply List.ext_getElem (by simp [reg.pub, hlen])
  intro j _ hj
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  exact ((reg.words hv hlen repeatCtx).1 j (by simpa using hj)).2

/-- The two claims opened together against the same code-order table. -/
def Opens (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let R := circuitRunAt c
  let pre := programPrefixRun c
  let q := hVal S pre.2 pre.1.2.2.1
  wordTrue t (bankTerms192 c.bank q.2) = q.1 ∧
    Claim.Holds (committedBitTable t)
      (codePointL (c.sh.folds.headD 0) (R.point S), R.value S c.wiring)

def openingPoint (c : Circuit) (S : Streams) : List E :=
  codePointL (c.sh.folds.headD 0) ((circuitRunAt c).point S)

def sentLane (c : Circuit) (S : Streams) (u : Nat) : E :=
  TransparentOpeningClaim.laneAt (F := bin192) S (programPrefixRun c).2.cur.apos u

/-- Evaluate the three-limb pad sum and compare the 64 sent lanes
with the true column evaluations of one supplied code-order table.
This test does not identify a table with the commitment root. -/
def checkTable (c : Circuit) (S : Streams) (t : TableWords) : Bool :=
  let pre := programPrefixRun c
  let q := hVal S pre.2 pre.1.2.2.1
  let z := openingPoint c S
  decide (evalTermsVal (padsOfTable c.bank t) 0 q.2 = q.1) &&
    (List.range 64).all fun u => decide (sentLane c S u = trueLane t (z.drop 6) u)

theorem column {stmt : List Nat} (hv : HidingVerified c plan stmt S) :
    laneDot ((openingPoint c S).take 6) (sentLane c S) = (circuitRunAt c).value S c.wiring := by
  have verified := hv.pcs
  simp only [binPcsVerifyAt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at verified
  exact verified.1.1.1 0 (by simp)

theorem Registered.opens {stmt : List Nat} (reg : Registered D c child)
    (hv : HidingVerified c plan stmt S) {t : TableWords} (checked : checkTable c S t = true) :
    Opens c S t := by
  simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at checked
  constructor
  · rw [wordTrue_bankTerms]
    exact checked.1
  · have n : ((circuitRunAt c).point S).length = 21 := by
      simp [RunAt.point, circuitRunAt, runAt, reg.shape, opening]
    have hz : 6 ≤ (openingPoint c S).length := by
      rw [openingPoint, codePointL_length _ _ (by rw [n, reg.shape]; decide), n]
      decide
    apply Classical.byContradiction
    intro bad
    obtain ⟨u, hu, ne⟩ := exists_bad_lane_of_false_claim t _ _ _ hz (column hv) bad
    exact ne (checked.2 u hu)

def Unmasked (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Prop :=
  Accepted (circuitRunAt c) S c.prod c.linear c.wiring c.runs (publicBits pub) c.tiling
    (padsOfTable c.bank t)

def checks (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : List E :=
  ((circuitRunAt c).queries S c.prod c.linear c.wiring c.runs (publicBits pub) c.tiling).map
    (· (padsOfTable c.bank t))

def BadFold (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Prop :=
  (∃ a ∈ checks c S pub t, a ≠ 0) ∧
    foldQ ((circuitRunAt c).lambda S) (checks c S pub t) = 0

theorem bad_fold_count {t : TableWords} (h : BadFold c S pub t) :
    (bin192.elems.filter fun a => decide (foldQ a (checks c S pub t) = 0)).length ≤
      (checks c S pub t).length - 1 :=
  fold_hides_few _ h.1 _ bin192.nodup_elems

theorem Registered.unmask (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33)
    {t : TableWords} (op : Opens c S t) : Unmasked c S pub t ∨ BadFold c S pub t := by
  have h := hiding_accepted_or_bad_fold c plan _ S hv t op.1
  dsimp only at h
  rw [reg.bits_eq hv hlen repeatCtx] at h
  rcases h with a | ⟨⟨q, hq, ne⟩, fold⟩
  · exact .inl a
  · exact .inr ⟨⟨_, List.mem_map_of_mem hq, ne⟩, fold⟩

/-- A failed seal equation on a checked table gives an actual bad fold
and the fixed-query root count at the replay's challenge. -/
theorem Registered.fold_of_failed_seal (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33)
    {t : TableWords} (h : checkTable c S t = true)
    (bad : let a := (circuitRunAt c).word
           let m := padsOfTable c.bank t
           a.e S * (a.av S m * a.bv S m + a.ab S m) ≠
             a.bv S m * m (a.sends + 1) + a.cross S m) :
    BadFold c S pub t ∧
      (bin192.elems.filter fun e => decide (foldQ e (checks c S pub t) = 0)).length ≤
        (checks c S pub t).length - 1 := by
  have fold := (reg.unmask hv hlen repeatCtx (reg.opens hv h)).resolve_left fun ok => bad ok.product
  exact ⟨fold, bad_fold_count fold⟩

/-- If the seal accepts an incorrect product, its challenge is uniquely
determined by the values and pads preceding that challenge. -/
def ProductGuess (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  a.av S m * a.bv S m ≠ a.ab S m ∧
    ∀ e : E, e * (a.av S m * a.bv S m + a.ab S m) =
      a.bv S m * m (a.sends + 1) + a.cross S m → a.e S = e

/-- The two claims of the word and wiring runs, before batching. -/
def ClaimsTrue (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  ∀ x ∈ (circuitRunAt c).claims S c.wiring,
    Dsig.Piop.Twist.mle (bits (readTrace t)) x.1 = x.2 (padsOfTable c.bank t)

def side (w : Trace) (f : SlabAndRow → SlabLin) (r : List E) : E :=
  Dsig.Piop.Twist.mle (bits fun i => (f ((table 14 (products spend)).getD i zeroRow)).eval w) r

/-- Initial claims of the inner reduction. The linear rows have only C. -/
def SidesTrue (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  let w := readTrace t
  side w SlabAndRow.a (a.r S) = a.av S m ∧
  side w SlabAndRow.b (a.r S) = a.bv S m ∧
  side w SlabAndRow.c (a.r S) = a.cv S m ∧
  Dsig.Piop.Twist.mle (defects 10 (linears spend) w) (a.u S) = zero

/-- A failed reduction has a true terminal claim and a false initial
claim at this transcript. These events include errors in batching and
sum-check. Their probabilities are not established here. -/
inductive Event (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Prop where
  | seal : ProductGuess c S t → Event c S pub t
  | batch : (¬ ClaimsTrue c S t) → Event c S pub t
  | inner : ClaimsTrue c S t → (¬ SidesTrue c S t) → Event c S pub t
  | outer : SidesTrue c S t →
      (circuitRunAt c).word.av S (padsOfTable c.bank t) *
        (circuitRunAt c).word.bv S (padsOfTable c.bank t) =
        (circuitRunAt c).word.ab S (padsOfTable c.bank t) →
      Dsig.Piop.Twist.mle (defects 14 (products spend) (readTrace t))
        ((circuitRunAt c).word.tau S) ≠ zero →
      Event c S pub t
  | wiring : ClaimsTrue c S t →
      Dsig.Piop.Twist.mle (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) ≠ zero →
      Event c S pub t
  | productRoot : Miss (defects 14 (products spend) (readTrace t)) ((circuitRunAt c).word.tau S) →
      Event c S pub t
  | linearRoot : Miss (defects 10 (linears spend) (readTrace t)) ((circuitRunAt c).word.u S) →
      Event c S pub t
  | wireRoot : Miss (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) →
      Event c S pub t

/-- For every candidate, either one of the two PCS claims is false on
it, or there is a located failure on that same table. This universal
conclusion rules out picking a convenient unrelated table as evidence. -/
def Failure (c : Circuit) (S : Streams) (pub : List W) : Prop :=
  ∀ t : TableWords, Opens c S t →
    BadFold c S pub t ∨ (Unmasked c S pub t ∧ Event c S pub t)

theorem Registered.draw_lengths (reg : Registered D c child) (S : Streams) :
    ((circuitRunAt c).word.tau S).length = 20 ∧
    ((circuitRunAt c).word.u S).length = 16 ∧ ((circuitRunAt c).wire.r S).length = 12 := by
  have h := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, _, _, count, _⟩, wire⟩, _⟩, _⟩, p⟩, l⟩ := h
  simp only [wireOk, Bool.and_eq_true, beq_iff_eq] at wire
  have mu := wire.1.1.2
  simp [WordAt.tau, WordAt.u, WireAt.r, circuitRunAt, runAt, wordAt, count, mu,
    (rows_match p).1.1, (rows_match l).1.1]

/-- A specific unsatisfied registered product row and a zero sample
produce a root of a nonzero residual polynomial. -/
theorem Registered.product_miss (reg : Registered D c child)
    {w : Trace} {x : Nat × SlabAndRow} (hx : x ∈ products spend) (bad : ¬ x.2.Sat w)
    (sample : Dsig.Piop.Twist.mle (defects 14 (products spend) w) ((circuitRunAt c).word.tau S) = zero) :
    Miss (defects 14 (products spend) w) ((circuitRunAt c).word.tau S) := by
  have p := reg.checked
  simp only [pins, Bool.and_eq_true] at p
  refine ⟨?_, sample⟩
  rw [(reg.draw_lengths S).1]
  exact Classical.byContradiction fun good => bad (rows_hold p.1.2 good x hx)

theorem Registered.at_table (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33)
    {t : TableWords} (op : Opens c S t) :
    spend.Sat pub (readTrace t) ∨ BadFold c S pub t ∨ (Unmasked c S pub t ∧ Event c S pub t) := by
  rcases reg.unmask hv hlen repeatCtx op with ok | bad
  · refine Or.symm (Classical.or_iff_not_imp_left.mpr fun no => ?_)
    have avoid : ¬ Event c S pub t := fun e => no (.inr ⟨ok, e⟩)
    let a := (circuitRunAt c).word
    let m := padsOfTable c.bank t
    have ab : a.av S m * a.bv S m = a.ab S m := Classical.byContradiction fun ne =>
      avoid (.seal ⟨ne, fun _ hx => (product_or_guess (F := bin192) ok.product hx).resolve_left ne⟩)
    have claims : ClaimsTrue c S t := Classical.byContradiction fun ne => avoid (.batch ne)
    have sides : SidesTrue c S t := Classical.byContradiction fun ne => avoid (.inner claims ne)
    have outer : Dsig.Piop.Twist.mle (defects 14 (products spend) (readTrace t)) (a.tau S) = zero :=
      Classical.byContradiction fun ne => avoid (.outer sides ab ne)
    have wire : Dsig.Piop.Twist.mle (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) = zero :=
      Classical.byContradiction fun ne => avoid (.wiring claims ne)
    obtain ⟨np,nl,nw⟩ := reg.draw_lengths S
    apply reg.of_tests _ hlen
    · rw [← np]
      exact fun nz => avoid (.productRoot ⟨nz, outer⟩)
    · rw [← nl]
      exact fun nz => avoid (.linearRoot ⟨nz, sides.2.2.2⟩)
    · rw [← nw]
      exact fun nz => avoid (.wireRoot ⟨nz, wire⟩)
  · exact .inr (.inl bad)

theorem banked_or_failure (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    (∃ w, (pool5SpendBanked 12).Sat pub w) ∨ Failure c S pub := by
  apply Classical.or_iff_not_imp_left.mpr
  intro absent t op
  exact (reg.at_table hv hlen repeatCtx op).resolve_left (fun h => absent ⟨_, h⟩)

theorem flat_or_failure (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    (∃ w, (pool5SpendCircuit 12).Sat pub w) ∨ Failure c S pub :=
  (banked_or_failure reg hv hlen repeatCtx).imp_left fun ⟨w,h⟩ =>
    ⟨_, pool5SpendBanked_sat 12 pub w h⟩

/-! ## Constructive statement completeness

The honest input here is the wallet's flat word assignment. Compute its
statement, validate the flat rows and copy the trace into bank and code
order. The remaining words are unconstrained by this copy. This does not
construct the randomized hiding proof or claim it always succeeds. -/

def flatWords (w : Trace) := (List.range 37).map w

def prepare (w : Trace) : Option (List W × List W) :=
  if layoutChecked (pool5SpendCircuit 12) &&
      (pool5SpendCircuit 12).andRows.all (MosaicVkRegistry.checkAndRow · w) then
    some (flatWords w, (flatWords w).drop 33)
  else none

def bankedTrace (w : Trace) := bankTrace (layoutOf (pool5SpendCircuit 12) bankStride) w

theorem prepared {w : Trace} (h : prepare w = some (pub,ctx)) :
    pub.length = 37 ∧ ctx = pub.drop 33 ∧ spend.Sat pub (bankedTrace w) ∧
    ∀ i < (pool5SpendCircuit 12).numWords,
      bankedTrace w ((layoutOf (pool5SpendCircuit 12) bankStride).pos i) = w i := by
  unfold prepare at h
  split at h
  · rename_i ok
    cases h
    rw [Bool.and_eq_true, List.all_eq_true] at ok
    have flat : (pool5SpendCircuit 12).Sat (flatWords w) w := by
      rw [Dsig.Compiler.SlabGadgets.sat_iff_pubIo]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro r hr
        have test := ok.2 r hr
        unfold MosaicVkRegistry.checkAndRow at test
        exact beq_iff_eq.mp test
      · intro r hr
        change r ∈ ([] : List SlabMul64Row) at hr
        simp at hr
      · intro r hr
        change r ∈ ([] : List ShoutReadRow) at hr
        simp at hr
    have banked := bankTrace_complete _ ok.1 _ w flat
    exact ⟨by simp [flatWords], rfl, banked.1, fun i hi => (banked.2 i hi).2⟩
  · cases h

/-- BankMap::bank leaves slot padding zero. WordAndCo::fill also
zeroes the logical word tail. -/
def walletTrace (w : Trace) (i : Nat) : W :=
  if live i then bankedTrace w i else 0#64

theorem Registered.wallet_copy (reg : Registered D c child)
    {w : Trace} (h : prepare w = some (pub,ctx)) (other : TableWords)
    (j : Nat) (hj : j < (pool5SpendCircuit 12).numWords) :
    readTrace (writeTrace (walletTrace w) other) (layout.pos j) = w j := by
  have b := reg.bounds
  simp only [bounded, Bool.and_eq_true, List.all_eq_true, List.mem_range] at b
  have use := b.1.1 j hj
  have valid := use
  simp only [live, decide_eq_true_eq] at valid
  rw [reg.read_write _ _ _ valid.1, walletTrace, ite_eq_left use]
  exact (prepared h).2.2.2 j hj

theorem Registered.honest (reg : Registered D c child)
    {w : Trace} (h : prepare w = some (pub,ctx)) (other : TableWords) :
    pub.length = 37 ∧ ctx = pub.drop 33 ∧
    spend.Sat pub (readTrace (writeTrace (walletTrace w) other)) := by
  obtain ⟨len, rep, sat, _⟩ := prepared h
  have p := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, mul, reads, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := p
  have bounds := reg.bounds
  simp only [bounded, Bool.and_eq_true, List.all_eq_true] at bounds
  have same (i : Nat) (hi : live i = true) :
      readTrace (writeTrace (walletTrace w) other) i = bankedTrace w i := by
    have ok := hi
    simp only [live, decide_eq_true_eq] at ok
    rw [reg.read_write _ _ i ok.1, walletTrace, ite_eq_left hi]
  rw [Dsig.Compiler.SlabGadgets.sat_iff_pubIo] at sat
  rw [Dsig.Compiler.SlabGadgets.sat_iff_pubIo, mul, reads]
  refine ⟨len, rep, sat.1.trans (List.map_congr_left ?_), fun r hr => ?_, by simp, by simp⟩
  · exact fun i hi => (same i (bounds.1.2 i hi)).symm
  · exact (row_sat_congr fun i hi => same i (bounds.2 r hr i hi)).mpr (sat.2.1 _ hr)

theorem Registered.program_iff (reg : Registered D c child) (S : Streams) :
    TransparentRun.accepts (TransparentVm.build {} (TransparentHiding.program c)).2.prog S ↔
      ProgramOk c S := (program_accepts_iff c reg.wf S).1

/-! ## The installed region, including the descriptor alternative -/

open SemVmRegionsEmit SemVmRefine TransparentRun
open TransparentMachine (Heap Ran IsMachine word nameOf readBy returnedWords)
open TransparentDuplex (realSponge)

/-- Keep the actual transcript, the repeated wiring words and the two
distinct external obligations. In the last alternative the set of tables
satisfying both opened claims is explicitly inhabited. -/
theorem machine (reg : register D c = some child)
    {b : SemBook} (hb : IsMachine b) {heap : Heap} {dom : UInt8} {main : Nat}
    (lo : main < 274877906944) (even : 2 ∣ main) {r : SRec}
    (run : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (name : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64)
    (out : returnedWords child heap main r = (pub ++ ctx).map BitVec.toNat)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
    ∃ S : Streams, IsProof child S ∧ HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S ∧
      (∀ j (hj : j < pub.length), S 0 ((circuitRunAt c).wire.a + 14 + j) = pub[j]) ∧
      ((∃ w, (pool5SpendBanked 12).Sat pub w) ∨ (¬ ∃ t, Opens c S t) ∨
        ((∃ t, Opens c S t) ∧ Failure c S pub)) := by
  have key := registered_of_register reg
  rcases hiding_machine_sound b hb heap dom main lo even r run D c plan child
      key.desc key.hc key.wf key.sh name with clash | ⟨s, hp, hv⟩
  · exact .inl clash
  rw [out] at hv
  refine .inr ⟨s, hp, hv, key.wiring_words hp hv hlen repeatCtx, ?_⟩
  rcases banked_or_failure key hv hlen repeatCtx with sat | failed
  · exact .inl sat
  · by_cases existsTable : ∃ t, Opens c s t
    · exact .inr (.inr ⟨existsTable, failed⟩)
    · exact .inr (.inl existsTable)

#tooth wrong_encoding :
    ∀ {D : List W} {c : Circuit} {child : Child},
      c.header[19]? = some 4 → register D c ≠ some child := by
  intro _ _ _ merged h
  have ok := (registered_of_register h).digest
  simp only [headerOk, decide_eq_true_eq] at ok
  have enc := congrArg (fun l => l[19]?) ok.2.2.1
  rw [List.getElem?_take_of_lt (by decide), merged] at enc
  exact (show some 4 ≠ frame[19]? by decide +kernel) enc

#tooth wrong_bank :
    ∀ {D : List W} {c : Circuit} {child : Child},
    c.bank ≠ bank → register D c ≠ some child := by
  intro _ _ _ ne h
  have p := (registered_of_register h).checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at p
  exact ne p.1.1.1.1.1.2.2.2.1

#tooth wrong_context :
    ∀ {D pub ctx : List W} {c : Circuit} {child : Child} {S : Streams},
      Registered D c child → pub.length = 37 → ctx = pub.drop 33 →
      (∃ j < 4, S 0 (93+j) ≠ S 0 (88+j)) →
      ¬ HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S := by
  rintro _ _ _ _ _ _ reg n rep ⟨j, hj, ne⟩ hv
  exact ne ((reg.words hv n rep).2 j hj)

#assert_std_axioms machine wrong_encoding wrong_bank wrong_context split_iff rows_match opening_ok registered_of_register
  Registered.sh Registered.len Registered.binding Registered.bank_at Registered.read_write Registered.write_pads
  Registered.words Registered.wiring_words Registered.of_tests miss_count
  column Registered.opens Registered.fold_of_failed_seal Registered.product_miss
  Registered.bits_eq bad_fold_count Registered.unmask Registered.draw_lengths Registered.at_table
  banked_or_failure flat_or_failure prepared Registered.wallet_copy Registered.honest Registered.program_iff

end PanZk.Zkvm.BankedSpendReceiver
