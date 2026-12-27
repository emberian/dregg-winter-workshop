import PanZk.Keccak.BankedForm
import Dsig.Compiler.SlabCall
import Dsig.Tooth
import PanZk.Pool.Pool5ConsolidateSlabEmit
import PanZk.Pool.Pool5PayWordSlabEmit
import PanZk.Pool.Pool5AssociationWprg

/-!
# Banked forms of the Solana pool's flat circuits

The JoinSplit banked form is authored by hand
(`Pool5JoinSplitAndPoi.pool5JoinSplitBankedStd`). The following families are the banked forms
(`BankedForm.bankedOf`) of their flat circuits:

* `pool5SpendBanked d` of `Pool5Spend.pool5SpendCircuit d`,
* `pool5ConsolidateBanked d width` of `Pool5Consolidate.pool5ConsolidateCircuit d width`,
* `coReceiptFillBanked d` of `CoReceiptFill.coReceiptFillCircuit d`,
* `pool5PayWordBanked d maxSteps` of `Pool5PayWord.pool5PayWordSettleCircuit d maxSteps`,
* `pool5AssociationBanked d` of `Pool5JoinSplitAndPoi.pool5AssociationProofFlat d`.

The projection theorems say a trace satisfying the banked circuit for a statement, renamed by its
layout, satisfies the flat circuit for the same statement. Every soundness theorem of the flat
circuit (`pool5SpendCircuit_sound`, `coReceiptFillCircuit_sound`,
`pool5PayWordSettleCircuit_sound`, `pool5AssociationProofFlat_sound`) is stated for every trace,
so it applies to the renamed one. For consolidation, `pool5ConsolidateBanked_sat` proves
equality of accepted statements using the inverse layout and the checked flat rows.

`emitPoolBanked` writes each banked circuit as `SLBC` v2 with its bank map (`.bmap`), the file the
Rust prover reads to move its flat trace into the banked one. It checks the inverse layout,
permutations and capacity pins before emitting each consolidation key. -/

namespace PanZk.Pool.PoolBanked

open Dsig.Compiler.SlabCircuit
open PanZk.Keccak.BankedForm (bankedOf bankedOf_sat layoutOf bankStride emitBanked)
open PanZk.Pool.Pool5Spend (pool5SpendCircuit)
open PanZk.Pool.Pool5Consolidate (pool5ConsolidateCircuit ConsolidateWidth)
open PanZk.Pool.CoReceiptFill (coReceiptFillCircuit)
open PanZk.Pool.Pool5PayWord (pool5PayWordSettleCircuit)
open PanZk.Pool.Pool5JoinSplitAndPoi (pool5AssociationProofFlat)

set_option autoImplicit false

/-- The banked `2-in / 3-out` spend at depth `d`. -/
def pool5SpendBanked (d : Nat) : SlabCircuit := bankedOf (pool5SpendCircuit d)

/-- The banked `2/4/8-to-1` dust consolidation at depth `d`. -/
def pool5ConsolidateBanked (d : Nat) (width : ConsolidateWidth := .eight) : SlabCircuit :=
  bankedOf (pool5ConsolidateCircuit d width)

/-- The banked Fill / Cancel / Reclaim circuit at depth `d`. -/
def coReceiptFillBanked (d : Nat) : SlabCircuit := bankedOf (coReceiptFillCircuit d)

/-- The banked PayWord settlement at depth `d` with `maxSteps` chain steps. -/
def pool5PayWordBanked (d maxSteps : Nat) : SlabCircuit :=
  bankedOf (pool5PayWordSettleCircuit d maxSteps)

/-- The banked association circuit at depth `d`. -/
def pool5AssociationBanked (d : Nat) : SlabCircuit := bankedOf (pool5AssociationProofFlat d)

/-- A trace satisfying `pool5SpendBanked d` satisfies `pool5SpendCircuit d`, renamed. -/
theorem pool5SpendBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5SpendBanked d).Sat pubIo w) :
    (pool5SpendCircuit d).Sat pubIo (fun i => w ((layoutOf (pool5SpendCircuit d) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5ConsolidateBanked d width` satisfies `pool5ConsolidateCircuit d width`, renamed. -/
theorem pool5ConsolidateBanked_flat (d : Nat) (width : ConsolidateWidth)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5ConsolidateBanked d width).Sat pubIo w) :
    (pool5ConsolidateCircuit d width).Sat pubIo
      (fun i => w ((layoutOf (pool5ConsolidateCircuit d width) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-! ## Lifting a flat trace

Identifying a call by its first chi row suffices for the projection. For the
converse the entire permutation and each of the four extra capacity pins must
follow from the flat rows. Check these conditions on the circuit, independently
of the statement and witness. -/

open PanZk.Keccak.BankedForm (BankLayout callBase bankCounts bankCounts_sum
  bankCircuit renameAnd_sat renameMul_sat)
open PanZk.Keccak.KeccakChunkBank (Chunk stdChunks stdChunks_cover bankCapWords permRow
  bankBlocks chunkBlock chunkBlock_view)
open Dsig.Compiler.SlabCall (rowWords mulWords row_sat_congr mul_sat_congr)
open Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak

/-- Invert the removal of each 325-word permutation from the body. -/
private def unsqueeze : List Nat → Nat → Nat
  | [], i => i
  | g :: gs, i => if i < g then i else g + 325 + unsqueeze gs (i - g)

/-- Which flat word to copy into a banked position. Padding words may be
arbitrary. Bank slots have stride 336 and each contributes 325 live words. -/
def flatIndex (L : BankLayout) (i : Nat) : Nat :=
  if i < L.bodyWords then unsqueeze L.gaps i
  else
    let rel := i - L.bodyWords
    callBase L.gaps (rel / bankStride) + rel % bankStride

def bankTrace (L : BankLayout) (w : Nat → BitVec 64) (i : Nat) :=
  w (flatIndex L i)

/-- Candidate starts in row space. Each is checked against the actual base
in word space, so an incomplete or misplaced permutation fails the check. -/
private def firstRows (rows : Array SlabAndRow) : Array Nat :=
  ((List.range rows.size).filter fun i =>
    let r := rows[i]!
    match r.c.terms.head? with
    | none => false
    | some t => decide (25 ≤ t.1 ∧ r = permRow (t.1 - 25) 0)).toArray

private def callChecked (rows : Array SlabAndRow) (start base : Nat) : Bool :=
  (List.range 300).all (fun n => decide (rows[start + n]? = some (permRow base n))) &&
  bankCapWords.all (fun m => decide (rows[start - 25 + m]? =
    some (SlabAndRow.eqLin (SlabLin.word (base + m)) SlabLin.zero)))

/-- A finite check of the inverse on all allocated words, all referenced
indices, and the concrete row witnesses for every call found by the layout. -/
def layoutChecked (F : SlabCircuit) : Bool :=
  let L := layoutOf F bankStride
  let rows := F.andRows.toArray
  let starts := firstRows rows
  let bounded := fun i => decide (i < F.numWords)
  (List.range F.numWords).all (fun i => decide
    (L.pos i < L.bodyWords + L.gaps.length * bankStride ∧ flatIndex L (L.pos i) = i)) &&
  F.pubIoWords.all bounded &&
  F.andRows.all (fun r => (rowWords r).all bounded) &&
  F.mulRows.all (fun r => (mulWords r).all bounded) &&
  (List.range L.gaps.length).all (fun k =>
    callChecked rows (starts[k]?.getD 0) (callBase L.gaps k))

private def FullSlot (w : Nat → BitVec 64) (base : Nat) : Prop :=
  (∀ n < 300, (permRow base n).Sat w) ∧
  ∀ m ∈ bankCapWords, w (base + m) = 0#64

private theorem checked_slot {rows : List SlabAndRow} {start base : Nat}
    {w : Nat → BitVec 64} (sat : ∀ r ∈ rows, r.Sat w)
    (h : callChecked rows.toArray start base = true) : FullSlot w base := by
  simp only [callChecked, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, List.getElem?_toArray] at h
  refine ⟨fun n hn => sat _ (List.mem_of_getElem? (h.1 n hn)), fun m hm => ?_⟩
  have pin := sat _ (List.mem_of_getElem? (h.2 m hm))
  rwa [eqLin_sat_iff, eval_word, eval_zero] at pin

private theorem copy_slot (L : BankLayout) (w : Nat → BitVec 64) (k : Nat)
    (h : FullSlot w (callBase L.gaps k)) :
    FullSlot (bankTrace L w) (L.bodyWords + k * bankStride) := by
  have copy : ∀ m < 325,
      bankTrace L w (L.bodyWords + k * bankStride + m) = w (callBase L.gaps k + m) := by
    intro m hm
    unfold bankTrace flatIndex bankStride
    rw [ite_eq_right (by omega)]
    congr 1
    dsimp only
    rw [show (L.bodyWords + k * 336 + m - L.bodyWords) / 336 = k by omega,
      show (L.bodyWords + k * 336 + m - L.bodyWords) % 336 = m by omega]
  constructor
  · intro n hn
    have row := h.1 n hn
    unfold permRow at row ⊢
    rw [chiRow_sat_iff] at row ⊢
    rw [Nat.add_assoc (L.bodyWords + k * bankStride + 25 * (n / 25)) 25 (n % 25),
      Nat.add_assoc (L.bodyWords + k * bankStride) (25 * (n / 25)) (25 + n % 25),
      copy _ (by omega), ← Nat.add_assoc, ← Nat.add_assoc, row]
    apply keccakRoundBV_congr
    intro j hj
    rw [Nat.add_assoc, Nat.add_assoc (L.bodyWords + k * bankStride),
      copy (25 * (n / 25) + j) (by omega)]
  · intro m hm
    have hm' : m < 325 := by
      simp only [bankCapWords, List.mem_cons, List.not_mem_nil] at hm
      rcases hm with rfl | rfl | rfl | rfl | hfalse <;> first | decide | contradiction
    rw [copy m hm', h.2 m hm]

private theorem chunk_complete (base stride count : Nat) (c : Chunk) (hc : c ∈ stdChunks)
    (w : Nat → BitVec 64) (slots : ∀ i < count, FullSlot w (base + i * stride)) :
    (chunkBlock base count stride c).Sat [] w := by
  have last : c.start + c.len ≤ 300 := by
    simp only [stdChunks, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil] at hc
    rcases hc with (rfl | ⟨k, hk, rfl⟩) | rfl | h
    · decide
    · dsimp only; omega
    · decide
    · contradiction
  intro r hr
  have slot := slots r hr
  have view := chunkBlock_view base count stride c r
  refine ⟨fun row hrow => ?_, by simp [chunkBlock]⟩
  change row ∈ c.rows at hrow
  rcases List.mem_append.mp hrow with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    let n := c.start + j
    have row := slot.1 n (by unfold n; omega)
    have fit : ∀ l < 50, 25 * (n / 25 - c.k0) + l < c.nRefs := by
      intro l hl; unfold Chunk.nRefs n; omega
    have idx : ∀ l, c.lo + (25 * (n / 25 - c.k0) + l) = 25 * (n / 25) + l := by
      intro l; unfold Chunk.lo Chunk.k0 n; omega
    unfold permRow at row
    rw [chiRow_sat_iff] at row ⊢
    rw [Nat.add_assoc _ 25, view _ (fit _ (by omega)), idx,
      ← Nat.add_assoc, ← Nat.add_assoc, row]
    apply keccakRoundBV_congr
    intro l hl
    rw [view _ (fit l (by omega)), idx, Nat.add_assoc]
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨lo, hi⟩ := stdChunks_cover.2 c hc m hm
    have hcap : m ∈ bankCapWords := by
      rw [← PanZk.Keccak.KeccakChunkBank.stdChunks_capWords]
      exact List.mem_flatMap.mpr ⟨c, hc, hm⟩
    rw [eqLin_sat_iff, eval_word, eval_zero, view _ (by omega),
      Nat.add_sub_of_le lo, slot.2 m hcap]

private theorem blocks_complete (stride : Nat) (w : Nat → BitVec 64) :
    ∀ (counts : List Nat) (base : Nat), (∀ k < counts.sum, FullSlot w (base + k * stride)) →
      ∀ b ∈ bankBlocks base stride stdChunks counts, b.Sat [] w
  | [], _, _, _, h => nomatch h
  | n :: ns, base, slots, b, hb => by
    rw [bankBlocks] at hb
    simp only [List.sum_cons] at slots
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact chunk_complete _ _ _ c hc w fun i hi => slots i (by omega)
    · apply blocks_complete stride w ns (base + n * stride) _ b h
      intro k hk
      simpa only [Nat.add_mul, Nat.add_assoc] using slots (n + k) (by omega)

/-- Constructive lifting for every flat satisfying assignment passing the
circuit-only layout check. Every allocated word can be read back. -/
theorem bankTrace_complete (F : SlabCircuit) (ok : layoutChecked F = true)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (sat : F.Sat pubIo w) :
    let L := layoutOf F bankStride
    (bankedOf F).Sat pubIo (bankTrace L w) ∧
      ∀ i < F.numWords, L.pos i < (bankedOf F).numWords ∧ bankTrace L w (L.pos i) = w i := by
  let L := layoutOf F bankStride
  simp only [layoutChecked, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨inv, pub⟩, rows⟩, mul⟩, calls⟩ := ok
  have copy : ∀ i < F.numWords, bankTrace L w (L.pos i) = w i :=
    fun i hi => congrArg w (inv i hi).2
  have bounded : ∀ i < F.numWords, L.pos i < (bankedOf F).numWords := by
    intro i hi
    change L.pos i < L.bodyWords + (bankCounts L.gaps.length).sum * bankStride
    rw [bankCounts_sum]
    exact (inv i hi).1
  refine ⟨?_, fun i hi => ⟨bounded i hi, copy i hi⟩⟩
  rw [sat_iff_blocks] at sat ⊢
  obtain ⟨io, _, hand, hmul, _⟩ := sat
  refine ⟨?_, ?_, ?_, ?_, by simp [bankedOf, bankCircuit]⟩
  · rw [io]
    change _ = (F.pubIoWords.map L.pos).map _
    rw [List.map_map]
    exact List.map_congr_left fun i hi => (copy i (pub i hi)).symm
  · apply blocks_complete
    rw [bankCounts_sum]
    intro k hk
    exact copy_slot L w k (checked_slot hand (calls k hk))
  · intro row hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    have mem := (List.mem_filter.mp hr').1
    exact (renameAnd_sat L.pos r _).mpr
      ((row_sat_congr (fun i hi => copy i (rows r mem i hi))).mpr (hand r mem))
  · intro row hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    exact (renameMul_sat L.pos r _).mpr
      ((mul_sat_congr (fun i hi => copy i (mul r hr' i hi))).mpr (hmul r hr'))

/-- Equal accepted statement sets under the layout check. The reverse map
copies the given flat witness, including every private opening. -/
theorem pool5ConsolidateBanked_sat (d : Nat) (width : ConsolidateWidth)
    (ok : layoutChecked (pool5ConsolidateCircuit d width) = true) (pubIo : List (BitVec 64)) :
    (∃ w, (pool5ConsolidateBanked d width).Sat pubIo w) ↔
    (∃ w, (pool5ConsolidateCircuit d width).Sat pubIo w) := by
  constructor
  · rintro ⟨w, sat⟩
    exact ⟨_, pool5ConsolidateBanked_flat d width pubIo w sat⟩
  · rintro ⟨w, sat⟩
    exact ⟨_, (bankTrace_complete _ ok pubIo w sat).1⟩

/-- An extra capacity pin really constrains the lifted witness. A nonzero
capacity word cannot pass even if every other slot is filled correctly. -/
#tooth nonzero_bank_capacity_refused :
    ∀ {F : SlabCircuit} {io : List (BitVec 64)} {w : Nat → BitVec 64} {k m : Nat},
      let L := layoutOf F bankStride
      k < L.gaps.length → m ∈ bankCapWords →
        w (L.bodyWords + k * bankStride + m) ≠ 0#64 → ¬ (bankedOf F).Sat io w := by
  intro F io w k m L hk hm nonzero sat
  have blocks := ((sat_iff_blocks _ _ _).mp sat).2.1
  have slot := PanZk.Keccak.KeccakChunkBank.bankBlocks_sat bankStride stdChunks stdChunks_cover
    w (bankCounts L.gaps.length) L.bodyWords blocks k (by rw [bankCounts_sum]; exact hk)
  rw [PanZk.Keccak.KeccakChunkBank.stdChunks_capWords] at slot
  exact nonzero (slot.2 m hm)

/-- A trace satisfying `coReceiptFillBanked d` satisfies `coReceiptFillCircuit d`, renamed. -/
theorem coReceiptFillBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (coReceiptFillBanked d).Sat pubIo w) :
    (coReceiptFillCircuit d).Sat pubIo
      (fun i => w ((layoutOf (coReceiptFillCircuit d) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5PayWordBanked d maxSteps` satisfies
`pool5PayWordSettleCircuit d maxSteps`, renamed. -/
theorem pool5PayWordBanked_sat (d maxSteps : Nat) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (pool5PayWordBanked d maxSteps).Sat pubIo w) :
    (pool5PayWordSettleCircuit d maxSteps).Sat pubIo
      (fun i => w ((layoutOf (pool5PayWordSettleCircuit d maxSteps) bankStride).pos i)) :=
  bankedOf_sat _ rfl rfl pubIo w h

/-- A trace satisfying `pool5AssociationBanked d` satisfies `pool5AssociationProofFlat d`,
renamed. -/
theorem pool5AssociationBanked_sat (d : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (pool5AssociationBanked d).Sat pubIo w) :
    (pool5AssociationProofFlat d).Sat pubIo
      (fun i => w ((layoutOf (pool5AssociationProofFlat d) bankStride).pos i)) :=
  bankedOf_sat _ rfl (by
    simp [pool5AssociationProofFlat, PanZk.Pool.Pool5JoinSplitAndPoi.unrollBlocks,
      SlabCircuit.allShoutReads, PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit,
      PanZk.Authmesh.UniformBlindVc.keccakBankBlock, UniformRowBlock.unrollReads,
      Dsig.Compiler.SlabDsl.SlabSt.toCircuit]) pubIo w h

/-- Write the banked circuits the Solana pool registers, and their depth-2 test forms, with their
bank maps: `pool5_spend_banked_d{2,12,20}`, `pool5_consolidate_banked_d{2,12}`,
`coreceipt_fill_banked_d{2,12}`, `pool5_payword_banked_d{2,12}_s16`,
`pool5_association_banked_d{2,6}` (`.slbc`, `.bmap`). When requested, write the depth-2
consolidation WPRG from the same flat circuit that supplies its eight-input banked key.
The two smaller widths add `pool5_consolidate_{2,4}in_banked_d{2,12}`. -/
def emitPoolBanked (out : String) (includeConsolidateWprg : Bool := false) : IO Unit := do
  for d in [2, Pool5Spend.pool5Depth, Pool5Spend.pool5MaxDepth] do
    emitBanked s!"pool5-spend d={d}" (pool5SpendCircuit d)
      s!"{out}/pool5_spend_banked_d{d}.slbc" s!"{out}/pool5_spend_banked_d{d}.bmap"
  for d in [2, 12] do
    let flat ← if includeConsolidateWprg && d == 2 then
        Pool5Consolidate.emitConsolidateFlat d s!"{out}/pool5_consolidate_d{d}.wprg"
      else pure (pool5ConsolidateCircuit d)
    unless layoutChecked flat do
      throw (IO.userError s!"pool5-consolidate d={d}: invalid inverse layout, permutation or capacity pin")
    emitBanked s!"pool5-consolidate d={d}" flat
      s!"{out}/pool5_consolidate_banked_d{d}.slbc" s!"{out}/pool5_consolidate_banked_d{d}.bmap"
    for width in [ConsolidateWidth.two, .four] do
      let stem := s!"{out}/pool5_consolidate_{width.capacity}in_banked_d{d}"
      let small := pool5ConsolidateCircuit d width
      unless layoutChecked small do
        throw (IO.userError s!"pool5-consolidate {width.capacity}in d={d}: invalid inverse layout, permutation or capacity pin")
      emitBanked s!"pool5-consolidate {width.capacity}in d={d}" small
        s!"{stem}.slbc" s!"{stem}.bmap"
    emitBanked s!"coreceipt-fill d={d}" (coReceiptFillCircuit d)
      s!"{out}/coreceipt_fill_banked_d{d}.slbc" s!"{out}/coreceipt_fill_banked_d{d}.bmap"
    emitBanked s!"pool5-payword d={d} s=16" (pool5PayWordSettleCircuit d 16)
      s!"{out}/pool5_payword_banked_d{d}_s16.slbc" s!"{out}/pool5_payword_banked_d{d}_s16.bmap"
  for d in [2, 6] do
    emitBanked s!"pool5-association d={d}" (pool5AssociationProofFlat d)
      s!"{out}/pool5_association_banked_d{d}.slbc" s!"{out}/pool5_association_banked_d{d}.bmap"

end PanZk.Pool.PoolBanked

#assert_std_axioms
  PanZk.Pool.PoolBanked.pool5SpendBanked_sat
  PanZk.Pool.PoolBanked.pool5ConsolidateBanked_flat
  PanZk.Pool.PoolBanked.bankTrace_complete
  PanZk.Pool.PoolBanked.nonzero_bank_capacity_refused
  PanZk.Pool.PoolBanked.pool5ConsolidateBanked_sat
  PanZk.Pool.PoolBanked.coReceiptFillBanked_sat
  PanZk.Pool.PoolBanked.pool5PayWordBanked_sat
  PanZk.Pool.PoolBanked.pool5AssociationBanked_sat
