import Dsig.Verifier.SlbcLength
import Dsig.Compiler.SlabKeyCodec
import Dsig.Compiler.ArxEncode
import Dsig.Curves.Circuits
import Dsig.Category.BlindedPortSlabEmit
import Dsig.Spine.SheetpanReceiptSlabEmit

/-! # The compiled witness check on the circuits sent as their witness

`check_encode_iff_sat` holds of a circuit within the format: every count and index fits a `u32`
(`FitsU32`), every witness-slice table lies inside the witness, and its bytes are fewer than
`2^64 - 1`. Here those hypotheses are discharged by the kernel (`decide +kernel`) for circuits whose
emitted bytes `dsig_slab::witness_proof` checks as a public statement's witness, none of which has a
lookup table (`no_tables`): the blinded-port buyer and seller legs (`blinded_port_buyer_leg.slbc`,
`blinded_port_seller_leg.slbc`) and the receipt slot (`sheetpan_receipt_slot.slbc`). For each,
`check` on its emitted bytes with their length and the public word count accepts exactly when the
circuit is satisfied. The naming circuit's are in `Dreggference.ObliviousNamingCheck`.

The bound on the bytes is decided on `slbcSize`, the encoding's length as a sum over the circuit's
rows, tables, reads and blocks (`Dsig.Verifier.SlbcLength`); the kernel builds no byte list.
-/

namespace Dsig.Verifier.SlbcCheckCUses

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc Dsig.Verifier.SlbcCheckC
  Dsig.Verifier.SlbcCheckCSound Dsig.Verifier.SlbcLength

set_option autoImplicit false

/-- A circuit without lookup tables has every table inside its witness. -/
theorem no_tables (c : SlabCircuit) (h : c.shoutTables.length = 0) : ∀ t ∈ c.shoutTables, t.WF c.numWords := by
  intro t ht; rw [List.eq_nil_of_length_eq_zero h] at ht; cases ht

theorem buyerLeg_fits : Dsig.Category.BlindedPortSlab.buyerLeg.FitsU32 := by decide +kernel
theorem buyerLeg_size : slbcSize Dsig.Category.BlindedPortSlab.buyerLeg < 2 ^ 64 - 1 := by decide +kernel

/-- **The buyer leg's emitted bytes**: the compiled check decides `buyerLeg.Sat`. -/
theorem buyerLeg_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.buyerLeg), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.buyerLeg)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Category.BlindedPortSlab.buyerLeg.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w buyerLeg_fits (no_tables _ (by decide +kernel)) buyerLeg_size hpub

theorem sellerLeg_fits : Dsig.Category.BlindedPortSlab.sellerLeg.FitsU32 := by decide +kernel
theorem sellerLeg_size : slbcSize Dsig.Category.BlindedPortSlab.sellerLeg < 2 ^ 64 - 1 := by decide +kernel

/-- **The seller leg's emitted bytes**: the compiled check decides `sellerLeg.Sat`. -/
theorem sellerLeg_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.sellerLeg), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Category.BlindedPortSlab.sellerLeg)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Category.BlindedPortSlab.sellerLeg.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w sellerLeg_fits (no_tables _ (by decide +kernel)) sellerLeg_size hpub

theorem receiptSlot_fits : Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.FitsU32 := by decide +kernel
theorem receiptSlot_size : slbcSize Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit < 2 ^ 64 - 1 := by decide +kernel

/-- **The receipt slot's emitted bytes**: the compiled check decides `sheetpanReceiptSlotCircuit.Sat`. -/
theorem receiptSlot_check_iff (pub : List (BitVec 64)) (w : Nat → BitVec 64) (hpub : pub.length < 2 ^ 32) :
    check (M ⟨toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit), w, pub⟩)
        (UInt64.ofNat (toL (encodeSlabCircuitSlbc Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit)).length)
        (UInt64.ofNat pub.length) = true
      ↔ Dsig.Spine.SheetpanReceiptSlabEmit.sheetpanReceiptSlotCircuit.Sat pub w :=
  check_encode_iff_sat_of_size _ pub w receiptSlot_fits (no_tables _ (by decide +kernel)) receiptSlot_size hpub

#assert_std_axioms buyerLeg_check_iff sellerLeg_check_iff receiptSlot_check_iff


/-! ## Checking the bytes the loaders accepted -/

/-- The byte reader supplies both the format bounds and the exact input to
`check_iff_sat`. A witness slice lying inside the witness is a separate condition. -/
theorem check_decoded_iff {bs : ByteArray} {c : SlabCircuit} (dec : decodeSlabCircuitSlbc bs = some c)
    (pub : List (BitVec 64)) (w : Nat → BitVec 64) (ht : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hlen : (toL bs).length < 2 ^ 64 - 1) (hp : pub.length < 2 ^ 32) :
    check (M ⟨toL bs, w, pub⟩) (UInt64.ofNat (toL bs).length) (UInt64.ofNat pub.length) = true ↔
      c.Sat pub w := by
  obtain ⟨fit, e⟩ := decodeSlabCircuitSlbc_sound dec
  rw [e] at hlen ⊢
  exact check_iff_sat c pub w fit ht hlen hp

section product
open Dsig.Compiler.SlabSum

/-- The last word must contribute to the value. For an exact product the
width bound thus controls the word count as well as the bit count. -/
theorem runFits_of_width {r : BitRun} {n : Nat} (hn : n < 2 ^ 32)
    (hw : r.WF n) (width : r.bits ≤ 319) : RunFits r := by
  obtain ⟨_, _, last, indices⟩ := hw
  exact ⟨by omega, by omega, fun i hi => Nat.lt_trans (indices i hi) hn⟩

theorem product_fits {a b z : List Nat} {n : Nat} (hn : n < 2 ^ 32)
    (wf : (SumRow.product a b z).WF 320 n)
    (hab : 64 * a.length + 64 * b.length ≤ 319) (hz : 64 * z.length ≤ 319) :
    SumFits (SumRow.product a b z) := by
  obtain ⟨weight, ha, hb⟩ := wf.1 _ List.mem_cons_self
  obtain ⟨coeff, hc⟩ := wf.2 _ List.mem_cons_self
  simp only [SumRow.product, SumFits, List.forall_mem_singleton, List.length_cons, List.length_nil]
  exact ⟨by decide, by decide, ⟨weight, runFits_of_width hn ha (show 64 * a.length ≤ 319 by omega),
    runFits_of_width hn hb (show 64 * b.length ≤ 319 by omega)⟩, coeff, runFits_of_width hn hc hz⟩

private theorem product_sat_iff {a b z : List Nat} {w : Nat → BitVec 64}
    (hab : 64 * a.length + 64 * b.length ≤ 319) (hz : 64 * z.length ≤ 319) :
    (SumRow.product a b z).Sat 320 w ↔ wordsVal w a * wordsVal w b = wordsVal w z := by
  refine ⟨SumRow.product_sound hab hz, fun h => ?_⟩
  simp [SumRow.Sat, SumRow.product, BitRun.val_whole, h]

/-- Append an exact whole-word product to a loaded base. On the emitted v4
bytes, acceptance decides the base and the ordinary integer multiplication. -/
theorem check_product_iff {bs : ByteArray} {c : SlabCircuit} (dec : decodeSlabCircuitSlbc bs = some c)
    (a b z : List Nat) (wf : (SumRow.product a b z).WF 320 c.numWords)
    (hab : 64 * a.length + 64 * b.length ≤ 319) (hz : 64 * z.length ≤ 319)
    (pub : List (BitVec 64)) (w : Nat → BitVec 64) (ht : ∀ t ∈ c.shoutTables, t.WF c.numWords)
    (hlen : (toL (encodeSlbc4 c [SumRow.product a b z])).length < 2 ^ 64 - 1)
    (hp : pub.length < 2 ^ 32) :
    let bytes := toL (encodeSlbc4 c [SumRow.product a b z])
    check (M ⟨bytes, w, pub⟩) (UInt64.ofNat bytes.length) (UInt64.ofNat pub.length) = true ↔
      c.Sat pub w ∧ wordsVal w a * wordsVal w b = wordsVal w z := by
  have fit := (decodeSlabCircuitSlbc_sound dec).1
  have hf := product_fits fit.1 wf hab hz
  dsimp only
  rw [check_encode_iff_sat4 c [SumRow.product a b z] pub w fit ht
      (by simpa only [List.forall_mem_singleton] using hf) (show 1 < 2 ^ 32 by decide) hlen hp,
    List.forall_mem_singleton]
  exact and_congr_right fun _ => product_sat_iff hab hz

open Dsig.Curves.Circuits

/-- The row at index i in the wide multiplier circuit emitted by CurvesEmit. -/
private def wideRow (n i : Nat) : SumRow :=
  let p := 4 * n + 4 * i
  SumRow.product [4 * i, 4 * i + 1] [4 * i + 2, 4 * i + 3] [p, p + 1, p + 2, p + 3]

private theorem benchWide_layout (n : Nat) :
    benchWide n = { slab := { numWords := 8 * n, pubIoWords := [], andRows := [] },
                    sums := (List.range n).map (wideRow n) } := by
  unfold benchWide benchWidePiece
  generalize List.range n = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    exact congrArg (fun c : CurveCircuit => { c with sums := wideRow n i :: c.sums }) ih

private theorem wholeRun_wf {xs : List Nat} {n : Nat} (hne : 0 < xs.length)
    (hi : ∀ j ∈ xs, j < n) : (BitRun.mk xs (64 * xs.length)).WF n :=
  ⟨Nat.mul_pos (by decide) hne, Nat.le_refl _, Nat.lt_add_of_pos_right (by decide), hi⟩

set_option exponentiation.threshold 512 in
/-- The operand pairs lie in the first 4n words. The four output words
of each row lie in the second 4n, including the final word of the last row. -/
private theorem wideRow_wf {n i : Nat} (hi : i < n) : (wideRow n i).WF 320 (8 * n) := by
  simp only [wideRow, SumRow.product, SumRow.WF, List.forall_mem_singleton]
  have weight : 1 < 2 ^ 320 := Nat.one_lt_two_pow (by decide)
  refine ⟨⟨weight, wholeRun_wf (by simp) ?_, wholeRun_wf (by simp) ?_⟩,
    weight, wholeRun_wf (by simp) ?_⟩ <;> simp <;> omega

/-- The compiled check on the emitted wide circuit decides every 128-by-128
product over the naturals. The u32 word count also bounds the encoded length. -/
theorem benchWide_check_iff (n : Nat) (hn : 8 * n < 2 ^ 32) (w : Nat → BitVec 64) :
    let bytes := toL (encodeCurveCircuit (benchWide n))
    check (M ⟨bytes, w, []⟩) (UInt64.ofNat bytes.length) 0 = true ↔
      ∀ i, i < n →
        let p := 4 * n + 4 * i
        wordsVal w [4 * i, 4 * i + 1] * wordsVal w [4 * i + 2, 4 * i + 3] =
          wordsVal w [p, p + 1, p + 2, p + 3] := by
  let c : SlabCircuit := { numWords := 8 * n, pubIoWords := [], andRows := [] }
  let rows := (List.range n).map (wideRow n)
  have fit : c.FitsU32 := by simp [c, SlabCircuit.FitsU32, hn]
  have count : rows.length = n := by simp [rows]
  have width : 256 ≤ 319 := by decide
  have fits : ∀ r ∈ rows, SumFits r := by
    simp only [rows, List.forall_mem_map, List.mem_range]
    intro i hi
    exact product_fits hn (wideRow_wf hi) width width
  have len : (toL (encodeSlbc4 c rows)).length < 2 ^ 64 - 1 := by
    have bound : (rows.map sumRowSize).sum ≤ 144 * rows.length := by
      apply sum_map_le
      simp only [rows, List.forall_mem_map]
      intro i _
      exact Nat.le_refl 144
    rw [toL_encodeSlbc4, specBytes4_length, slbcSize4, show bodySize c = 0 by rfl]
    simp only [show c.blocks.isEmpty = true by rfl, ↓reduceIte]
    split <;> omega
  have sat : c.Sat [] w := by
    simp [c, SlabCircuit.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]
  rw [benchWide_layout]
  refine (check_encode_iff_sat4 c rows [] w fit (no_tables _ rfl) fits (by omega) len (by decide)).trans ?_
  simp only [sat, true_and, rows, List.forall_mem_map, List.mem_range]
  unfold wideRow
  exact forall_congr' fun _ => forall_congr' fun _ => product_sat_iff width width

#assert_std_axioms wholeRun_wf wideRow_wf benchWide_check_iff

end product

section calls
open Dsig.Compiler Dsig.Compiler.Arx Dsig.Compiler.SlabCall

theorem opFits_of_scan {w : Nat} {p : Prog w} (scan : p.fits = true) {op : Op w}
    (mem : op ∈ p.ops) : OpFits op := by
  have bound := Prog.short_of_fits scan mem
  cases op <;> exact bound

theorem progFits_of_scan {w : Nat} {p : Prog w} (width : w = 32 ∨ w = 64)
    (scan : p.fits = true) : ProgFits p := by
  obtain ⟨wf, count, outs, _⟩ := (Prog.fits_iff p).mp scan
  exact ⟨width, wf, fun _ h => opFits_of_scan scan h, count, outs⟩

theorem famFit_of_key {i o : Nat} {f : Family} (h : SlabKey.familyFits i o f) : FamFit f i o := by
  obtain ⟨count, ins, outs, left, right⟩ := h
  refine ⟨count, ins, outs, fun x hx => ?_⟩
  exact (List.mem_append.mp hx).elim (left x) (right x)

/-- SLCL treats the program payload as opaque. Check the supplied program
with ARXP's scan as well, including the parity required by packed calls. -/
def programOk : CallKind → Bool
  | .keccak => true
  | .arx w p => decide (w = 32 ∨ w = 64) && p.fits
  | .arx2 p => p.fits && decide (p.inputs % 2 = 0) && decide (p.outputs.length % 2 = 0)

/-- Restore the relation from the named coprocessor, never from the erased key. -/
def typedBlock (x : CallKind × List Family) : CallBlock := ⟨x.1.co, x.2⟩

theorem callFits_of_key (k : CallKind) (fs : List Family) (ok : programOk k = true)
    (fit : (SlabKey.CallBlock.form (typedBlock (k, fs))).FitsU32) :
    k.Fits (typedBlock (k, fs)) := by
  obtain ⟨_, params, _, _, nf, fam⟩ := fit
  have ff := fun f hf => famFit_of_key (fam f hf)
  cases k with
  | keccak => exact ⟨rfl, nf, ff⟩
  | arx w p =>
    simp only [programOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨rfl, progFits_of_scan ok.1 ok.2, params, nf, ff⟩
  | arx2 p =>
    simp only [programOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨rfl, progFits_of_scan (Or.inl rfl) ok.1.1, params, ok.1.2, ok.2, nf, ff⟩

theorem kindsFit_of_key (xs : List (CallKind × List Family))
    (ok : xs.all (fun x => programOk x.1) = true)
    (fit : ∀ b ∈ (xs.map typedBlock).map SlabKey.CallBlock.form, b.FitsU32) :
    KindsFit (xs.map Prod.fst) (xs.map typedBlock) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨k, fs⟩ := x
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.map_cons, List.forall_mem_cons] at fit
    exact ⟨callFits_of_key k fs ok.1 fit.1, ih ok.2 fit.2⟩

private theorem call_bytes_eq (x : CallKind × List Family) :
    SlabKey.callBytes (SlabKey.CallBlock.form (typedBlock x)) = callBytes (typedBlock x) := by
  have fam : SlabKey.familyBytes = famBytes := by
    funext f
    simp only [SlabKey.familyBytes, famBytes, List.flatMap_append]
    rfl
  have tag : toL x.1.co.tag.toUTF8 = x.1.co.tag.toUTF8.toList := by
    cases x.1 with
    | keccak => decide +kernel
    | arx => change toL "arx".toUTF8 = "arx".toUTF8.toList; decide +kernel
    | arx2 => change toL "arx2".toUTF8 = "arx2".toUTF8.toList; decide +kernel
  simp only [SlabKey.callBytes, SlabKey.CallBlock.form, typedBlock, callBytes, fam,
    SlabKey.toL_length, List.append_assoc] <;> rw [tag]

def typedCircuit (base : SlabCircuit) (xs : List (CallKind × List Family)) : Circuit :=
  ⟨base, xs.map typedBlock⟩

/-- Matching a parsed key to the chosen programs checks their actual bytes
and port counts. The resulting check reads the very same SLCL input. -/
theorem checkSlcl_decoded_iff (base : SlabCircuit) (xs : List (CallKind × List Family))
    {bs : ByteArray} (dec : SlabKey.decodeKey bs = some (SlabKey.Circuit.key (typedCircuit base xs)))
    (ok : xs.all (fun x => programOk x.1) = true) (pub : List (BitVec 64)) (w : Nat → BitVec 64)
    (ht : ∀ t ∈ base.shoutTables, t.WF base.numWords)
    (ha : base.numWords + advLen (xs.map Prod.fst) (xs.map typedBlock) < 2 ^ 64)
    (hlen : (toL bs).length < 2 ^ 64 - 1) (hp : pub.length < 2 ^ 32) :
    checkSlcl (M ⟨toL bs, w, pub⟩) (UInt64.ofNat (toL bs).length) (UInt64.ofNat pub.length) = true ↔
      (typedCircuit base xs).Sat pub w ∧ AdvBlocks w (xs.map Prod.fst) (xs.map typedBlock) base.numWords := by
  obtain ⟨⟨fit, len, nc, forms⟩, bytes⟩ := SlabKey.decodeKey_sound dec
  have hb : (specBytes base).length < 2 ^ 32 := by
    rw [← toL_encode, SlabKey.toL_length]
    exact len
  have hn : (xs.map typedBlock).length < 2 ^ 32 := by
    rw [← List.length_map (f := SlabKey.CallBlock.form)]
    exact nc
  have eq : toL bs = slclBytes (typedCircuit base xs) := by
    rw [bytes]
    simp only [SlabKey.keySpecBytes, SlabKey.Circuit.key, typedCircuit, slclBytes, toL_encode,
      List.length_map, List.flatMap_map, call_bytes_eq, List.append_nil]
  rw [eq] at hlen ⊢
  exact checkSlcl_iff (typedCircuit base xs) (xs.map Prod.fst) pub w fit ht hb
    (kindsFit_of_key xs ok forms) hn ha hlen hp

end calls

#assert_std_axioms check_decoded_iff check_product_iff checkSlcl_decoded_iff

end Dsig.Verifier.SlbcCheckCUses
