import Dsig.Category.BlindedPortSlabEmit
import PanZk.Bushel.SparseCompile
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Bushel.SaltedLeafSlab` — a hidden-value cell turn on a shared salted object

`PanZk.Bushel.SparseCompile` proves what peers learn from the published leaf digests of a shared
object (`publicLeafDeltas_reconstruct_all_paths`) and what an accepted one-cell turn does to the
hidden store when a proof ties its old and new leaves to values (`saltedCellTurn_sound`). This
file is that proof: a Lean-emitted `SlabCircuit` whose public words are the two leaf digests and
the public amounts, and whose witness holds the values and the salts.

* `saltLeafLeg inner cell` extends any circuit with the salted leaf of one of its words:
  `TurboSHAKE256("SPARSE_SALT_LEAF_V1" ‖ LE(word) ‖ salt₂₅₆)[..50]`, enforced in-circuit by
  `emitTurboShake12Commit`, its seven words public (`saltLeafLeg_sound`).
* `cellOpInner` is the operation on one balance cell: words `0` old value, `1` new value,
  `2` debit, `3` credit, `4` the common sum, with `old + credit = sum = new + debit` over the
  naturals. Debit and credit are public.
* `cellOpLeg` salts the old value and the new value: public words are
  `[debit, credit] ++ oldLeaf ++ newLeaf` (16 words). `cellOpLeg_sound` reads off the relation
  and both digests.
* **`cellOpTurn_sound`**: an accepted `cellOpLeg` proof whose two leaves form the one entry of a
  turn that `saltedSparseVerify` accepts against the root of a hidden store means, or a hash
  collides, that the hidden value of the cell became `old + credit - debit` (no wrap) under a
  fresh salt and the new root is the root of that store.

Word layout of `cellOpLeg` (665 words): inner `0 ..< 5`; old-leaf salt `5 ..< 9`, its Keccak
states `9 ..< 334`, tail `334`; new-leaf salt `335 ..< 339`, its Keccak states `339 ..< 664`,
tail `664`. Public words: `2, 3`, `309 ..< 315, 334`, `639 ..< 645, 664`.
-/

namespace PanZk.Bushel.SaltedLeafSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabKeccak
open Dsig.Category.BlindedPortSlab (saltWords)

set_option autoImplicit false

/-- `"SPARSE_SALT_LEAF_V1"`. -/
def sparseSaltLeafTag : List UInt8 :=
  [0x53, 0x50, 0x41, 0x52, 0x53, 0x45, 0x5F, 0x53, 0x41, 0x4C, 0x54, 0x5F, 0x4C, 0x45, 0x41, 0x46,
    0x5F, 0x56, 0x31]

/-- `inner` extended with the salted leaf of word `cell`: four salt words, then the commitment. -/
def saltLeafLeg (inner : SlabCircuit) (cell : Nat) : SlabCircuit :=
  { numWords := inner.numWords + 4 + 326
    pubIoWords := inner.pubIoWords ++ commitPubWords (inner.numWords + 4)
    andRows := inner.andRows ++
      emitTurboShake12Commit (inner.numWords + 4) sparseSaltLeafTag
        ([cell] ++ saltWords inner) 0x1F
    mulRows := inner.mulRows
    shoutTables := inner.shoutTables
    shoutReads := inner.shoutReads
    blocks := inner.blocks }

/-- `"SPARSE_SALT_LEAF_V1" ++ LE(value) ++ LE(salt words)`. -/
def leafPreimage (v : BitVec 64) (salt : List (BitVec 64)) : List UInt8 :=
  sparseSaltLeafTag ++ [v].flatMap le8 ++ salt.flatMap le8

/-- The salted leaf of a value as the seven public words of a 50-byte digest. -/
def cellLeafHash (v : BitVec 64) (salt : List (BitVec 64)) : List (BitVec 64) :=
  turboShake256Block50 (leafPreimage v salt) 0x1F

theorem saltLeafLeg_allAndRows (inner : SlabCircuit) (cell : Nat) :
    (saltLeafLeg inner cell).allAndRows = inner.allAndRows ++
      emitTurboShake12Commit (inner.numWords + 4) sparseSaltLeafTag
        ([cell] ++ saltWords inner) 0x1F := by
  simp only [SlabCircuit.allAndRows, saltLeafLeg, List.append_assoc]

theorem saltLeafLeg_allShoutReads (inner : SlabCircuit) (cell : Nat) :
    (saltLeafLeg inner cell).allShoutReads = inner.allShoutReads := rfl

/-- **A salted-leaf leg holds exactly when the inner circuit holds, the commitment rows hold, and
the trailing public words are the digest words.** -/
theorem saltLeafLeg_sat_iff (inner : SlabCircuit) (cell : Nat)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    (saltLeafLeg inner cell).Sat pubIo w ↔
      inner.Sat (pubIo.take inner.pubIoWords.length) w ∧
      (∀ r ∈ emitTurboShake12Commit (inner.numWords + 4) sparseSaltLeafTag
        ([cell] ++ saltWords inner) 0x1F, r.Sat w) ∧
      pubIo.drop inner.pubIoWords.length = (commitPubWords (inner.numWords + 4)).map w := by
  rw [sat_iff_pubIo, sat_iff_pubIo, saltLeafLeg_allAndRows, saltLeafLeg_allShoutReads]
  show (pubIo = (inner.pubIoWords ++ commitPubWords (inner.numWords + 4)).map w ∧
      (∀ r ∈ inner.allAndRows ++ emitTurboShake12Commit (inner.numWords + 4) sparseSaltLeafTag
        ([cell] ++ saltWords inner) 0x1F, r.Sat w) ∧
      (∀ r ∈ inner.mulRows, r.Sat w) ∧
      (∀ rd ∈ inner.allShoutReads, rd.Sat inner.shoutTables w)) ↔ _
  rw [forall_mem_append', List.map_append]
  have hsplit : pubIo = inner.pubIoWords.map w ++ (commitPubWords (inner.numWords + 4)).map w ↔
      pubIo.take inner.pubIoWords.length = inner.pubIoWords.map w ∧
        pubIo.drop inner.pubIoWords.length = (commitPubWords (inner.numWords + 4)).map w := by
    constructor
    · intro h
      rw [h]
      exact ⟨List.take_left' (List.length_map _), List.drop_left' (List.length_map _)⟩
    · intro h
      rw [← List.take_append_drop inner.pubIoWords.length pubIo, h.1, h.2]
  rw [hsplit]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h1, h3, h5, h6⟩, h4, h2⟩
  · rintro ⟨⟨h1, h3, h5, h6⟩, h4, h2⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩

/-- **Soundness of a salted-leaf leg**: the inner relation holds on the committed trace, and the
trailing seven public words are the salted leaf of the cell's word under the four salt words. -/
theorem saltLeafLeg_sound (inner : SlabCircuit) (cell : Nat)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (saltLeafLeg inner cell).Sat pubIo w) :
    inner.Sat (pubIo.take inner.pubIoWords.length) w ∧
      pubIo.drop inner.pubIoWords.length =
        cellLeafHash (w cell) ((saltWords inner).map w) := by
  obtain ⟨h1, h2, h3⟩ := (saltLeafLeg_sat_iff inner cell pubIo w).1 h
  refine ⟨h1, ?_⟩
  rw [h3, turboShake12Commit_sound _ _ _ _ w h2, List.map_append, List.flatMap_append,
    ← List.append_assoc]
  rfl

/-- A salted-leaf leg over a well-formed inner circuit with an in-range cell is well formed. -/
theorem saltLeafLeg_wf (inner : SlabCircuit) (cell : Nat) (hwf : inner.WF)
    (hc : cell < inner.numWords) : (saltLeafLeg inner cell).WF := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hwf
  have hle : inner.numWords ≤ inner.numWords + 4 + 326 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ∀ idx ∈ inner.pubIoWords ++ commitPubWords (inner.numWords + 4),
      idx < inner.numWords + 4 + 326
    rw [forall_mem_append']
    refine ⟨fun i hi => Nat.lt_of_lt_of_le (h1 i hi) hle, ?_⟩
    intro i hi
    simp [commitPubWords] at hi
    omega
  · show ∀ r ∈ (saltLeafLeg inner cell).allAndRows, r.Bounded (inner.numWords + 4 + 326)
    rw [saltLeafLeg_allAndRows, forall_mem_append']
    refine ⟨fun r hr => andRow_bounded_mono (h2 r hr) hle,
      emitTurboShake12Commit_bounded (by omega) ?_⟩
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · simp at h
      omega
    · simp [saltWords] at h
      omega
  · exact fun r hr => mulRow_bounded_mono (h3 r hr) hle
  · exact fun t ht => table_wf_mono (h4 t ht) hle
  · exact fun rd hrd => read_bounded_mono (h5 rd hrd) hle

/-! ## The balance cell operation -/

/-- Words: `0` old value, `1` new value, `2` debit, `3` credit, `4` the common sum. Debit and
credit are public. `old + credit = sum` and `new + debit = sum` over the naturals. -/
def cellOpInner : SlabCircuit :=
  { numWords := 5
    pubIoWords := [2, 3]
    andRows := addNoOverflowRows 0 3 4 ++ addNoOverflowRows 1 2 4 }

theorem cellOpInner_sat_iff (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    cellOpInner.Sat pubIo w ↔
      pubIo = [w 2, w 3] ∧ (w 0).toNat + (w 3).toNat = (w 4).toNat ∧
        (w 1).toNat + (w 2).toNat = (w 4).toNat := by
  rw [sat_iff_pubIo]
  have hrows : cellOpInner.allAndRows = addNoOverflowRows 0 3 4 ++ addNoOverflowRows 1 2 4 := rfl
  have hreads : cellOpInner.allShoutReads = [] := rfl
  rw [hrows, hreads, forall_mem_append', addNoOverflowRows_sat_iff, addNoOverflowRows_sat_iff]
  have hmul : cellOpInner.mulRows = [] := rfl
  rw [hmul]
  simp only [List.not_mem_nil, false_implies, implies_true, and_true]
  rfl

theorem cellOpInner_wf : cellOpInner.WF := by
  refine ⟨fun i hi => ?_, ?_, fun r hr => by simp [cellOpInner] at hr,
    fun t ht => by simp [cellOpInner] at ht,
    fun rd hrd => by simp [cellOpInner, SlabCircuit.allShoutReads] at hrd⟩
  · simp [cellOpInner] at hi
    show i < 5
    omega
  · show ∀ r ∈ addNoOverflowRows 0 3 4 ++ addNoOverflowRows 1 2 4, r.Bounded 5
    rw [forall_mem_append']
    exact ⟨addNoOverflowRows_bounded (by decide) (by decide) (by decide),
      addNoOverflowRows_bounded (by decide) (by decide) (by decide)⟩

/-- The emitted circuit: the cell operation with its old value and its new value salted. -/
def cellOpLeg : SlabCircuit := saltLeafLeg (saltLeafLeg cellOpInner 0) 1

theorem cellOpLeg_wf : cellOpLeg.WF :=
  saltLeafLeg_wf _ 1 (saltLeafLeg_wf _ 0 cellOpInner_wf (by decide)) (by decide)

/-- **The cell operation leg.** An accepted proof shows the public debit and credit, the balance
relation `old + credit = new + debit` without wrap, and the two public leaf digests: the salted
leaf of the old value under salt words `5 ..< 9` and of the new value under `335 ..< 339`. -/
theorem cellOpLeg_sound (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : cellOpLeg.Sat pubIo w) :
    ((pubIo.take 9).take 2 = [w 2, w 3] ∧ (w 0).toNat + (w 3).toNat = (w 4).toNat ∧
        (w 1).toNat + (w 2).toNat = (w 4).toNat) ∧
      (pubIo.take 9).drop 2 = cellLeafHash (w 0) [w 5, w 6, w 7, w 8] ∧
      pubIo.drop 9 = cellLeafHash (w 1) [w 335, w 336, w 337, w 338] := by
  obtain ⟨h1, h2⟩ := saltLeafLeg_sound (saltLeafLeg cellOpInner 0) 1 pubIo w h
  obtain ⟨h3, h4⟩ := saltLeafLeg_sound cellOpInner 0 _ w h1
  exact ⟨(cellOpInner_sat_iff _ w).1 h3, h4, h2⟩

/-- **A hidden-value turn on a shared object.** Let a hidden store `w` with salts `salt` commit
the root a turn starts from, under the salted leaf hash and a node hash `node`. Take an accepted
`cellOpLeg` proof with public words `[debit, credit] ++ oldLeaf ++ newLeaf`, and let
`saltedSparseVerify` accept the single entry `(k, oldLeaf, newLeaf, path)` with root `postRoot`.
Then the node hash collides, or two values share a salted leaf, or the cell's hidden value `v`
went to `v'` with `v' + debit = v + credit` over the naturals, under a fresh salt, and
`postRoot` is the root of the store with `v'` written at `k`. -/
theorem cellOpTurn_sound (node : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (d : Nat) (w : Nat → BitVec 64) (salt : Nat → List (BitVec 64)) (k : Nat)
    (path : List (List (BitVec 64))) (postRoot : List (BitVec 64))
    (pubIo : List (BitVec 64)) (wit : Nat → BitVec 64) (debit credit : BitVec 64)
    (hsat : cellOpLeg.Sat pubIo wit) (hpub : pubIo.take 2 = [debit, credit])
    (hver : saltedSparseVerify node d (mroot id node d (leafDigests cellLeafHash w salt))
      [(k, (pubIo.take 9).drop 2, pubIo.drop 9, path)] = some postRoot) :
    Dsig.CollisionIn (fun p => node p.1 p.2)
        (updateNodeInputs id node d (leafDigests cellLeafHash w salt)
          [(k, (pubIo.take 9).drop 2, pubIo.drop 9, path)]) ∨
      Dsig.CollisionIn (fun p => cellLeafHash p.1 p.2)
        [(wit 0, [wit 5, wit 6, wit 7, wit 8]), (w k, salt k)] ∨
      ((wit 1).toNat + debit.toNat = (w k).toNat + credit.toNat ∧
        postRoot = mroot id node d (leafDigests cellLeafHash (upd w k (wit 1))
          (upd salt k [wit 335, wit 336, wit 337, wit 338]))) := by
  obtain ⟨⟨hp, hr1, hr2⟩, hIn, hOut⟩ := cellOpLeg_sound pubIo wit hsat
  have hp' : [wit 2, wit 3] = [debit, credit] := by
    rw [← hp, ← hpub, List.take_take]
    all_goals rfl
  simp only [List.cons.injEq, and_true] at hp'
  have hR : (wit 1).toNat + debit.toNat = (wit 0).toNat + credit.toNat := by
    rw [← hp'.1, ← hp'.2]
    omega
  exact saltedCellTurn_sound node cellLeafHash
    (fun vIn vOut => vOut.toNat + debit.toNat = vIn.toNat + credit.toNat) d w salt k _ _ path
    postRoot hver (wit 0) (wit 1) [wit 5, wit 6, wit 7, wit 8] [wit 335, wit 336, wit 337, wit 338]
    hIn.symm hOut.symm hR

/-! ## Emitted artifact -/

/-- `SLBC` bytes of `cellOpLeg`. -/
def cellOpLegSlbc : ByteArray := encodeSlabCircuitSlbc cellOpLeg

#assert_std_axioms cellOpLeg_sound
#assert_std_axioms cellOpTurn_sound

end PanZk.Bushel.SaltedLeafSlab
