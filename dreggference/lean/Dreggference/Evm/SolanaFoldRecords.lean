-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SolanaFoldReceipt
import Dreggference.Evm.SolanaRecordsWprg
import Solana.AlpenglowBlock

/-!
# Records from the last bank of a fold

The receiver holds an enrolled epoch schedule for the configured genesis.
It runs Votor on the supplied certificate and shred opening. The slot is
the batch sequence. The certified bank hash is both the output of the
final close and the private input to the existing records WPRG.

The batch selects a nonempty ordered subset of changed outcome accounts.
The receiver checks the entire post-image, including owner and address,
against the disclosed final delta before computing the gate tree. No
account list, root, digest or parent bank is held by the receiver.
-/

namespace Dreggference.Evm.SolanaFoldRecords

open Solana
open PanZk.Solana (Change image post)
open PanZk.Passkey (beBytes)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.WhirOrderGate (Params depth node climbs)
open Dreggference.Evm.ShieldedIntentOnboarding (above Clash climbs_tree pathBlocks treeBlocks)
open Dreggference.Evm.SolanaRecordsWprg
open Dreggference.Evm.SolanaFoldReceipt (Cut Trace Last Reached)

set_option autoImplicit false

/-- The exact live non-executable image of the configured program. -/
def account (p : Params) (a : SlotRecord) : List UInt8 :=
  image a.address.toList ⟨a.lamports, a.data.toList, false, word p.program⟩

def selected (p : Params) (cs : List Change) (rows : List SlotRecord) : Bool :=
  let images := post cs
  decide (0 < rows.length ∧ rows.length ≤ 2 ^ depth ∧ (rows.map SlotRecord.address).Nodup) &&
    rows.all fun a => decide (0 < a.lamports.toNat ∧
      a.data.toList.take 8 = "JSP2REV1".toUTF8.toList ∧ account p a ∈ images)

/-- Skip the empty branches of the depth-16 tree. -/
def tree (leaves : Nat → Nat) (count : Nat) : Nat → Nat → Nat
  | 0, i => leaves i
  | k + 1, i =>
    if count ≤ i * 2 ^ (k + 1) then emptyRoot (k + 1)
    else node (tree leaves count k (2 * i)) (tree leaves count k (2 * i + 1))

theorem vacant {f : Nat → Nat} {n : Nat} (pad : ∀ j, n ≤ j → f j = 0)
    (k i : Nat) (h : n ≤ i * 2 ^ k) : above f k i = emptyRoot k := by
  induction k generalizing i with
  | zero => exact pad i (by simpa using h)
  | succ k ih =>
    have lo : n ≤ 2 * i * 2 ^ k := by
      rw [Nat.pow_succ] at h
      rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
      exact h
    have hi : n ≤ (2 * i + 1) * 2 ^ k := by
      rw [Nat.add_mul]
      exact Nat.le_trans lo (Nat.le_add_right ..)
    rw [above, emptyRoot, ih _ lo, ih _ hi]

theorem tree_eq {f : Nat → Nat} {n : Nat} (pad : ∀ j, n ≤ j → f j = 0)
    (k i : Nat) : tree f n k i = above f k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [tree]
    split
    · exact (vacant pad _ _ ‹_›).symm
    · rw [above, ih, ih]

def rootOf (p : Params) (rows : List SlotRecord) : Nat :=
  let leaves := (rows.map fun a => recordLeaf (a.bytes p)).toArray
  tree (fun i => leaves[i]?.getD 0) rows.length depth 0

theorem root_eq (p : Params) (rows : List SlotRecord) :
    rootOf p rows = above (slotLeaves p rows) depth 0 := by
  have read : (fun i => (rows.map fun a => recordLeaf (a.bytes p)).toArray[i]?.getD 0) =
      slotLeaves p rows := by
    funext i
    simp only [List.getElem?_toArray, List.getElem?_map, slotLeaves]
    cases rows[i]? <;> rfl
  unfold rootOf
  dsimp only
  rw [read]
  apply tree_eq
  intro j hj
  rw [slotLeaves, List.getElem?_eq_none hj]
  rfl

structure Evidence where
  opening : AlpenglowBlock.Witness
  cert : Votor.Certificate
  target : Votor.Target
  cut : Cut
  changes : List Change
  rows : List SlotRecord

/-- The receiver supplies the voter schedule. In this profile its network
identifier is the big-endian genesis hash. No schedule updates are accepted. -/
def verify (p : Params) (s : Votor.Schedule) (seq root anchor : Nat) (e : Evidence) : Bool :=
  decide (s.network = p.genesis ∧ e.target.slot = seq ∧ seq < 2 ^ 64 ∧
    e.target.bank < 2 ^ 256 ∧ e.target.bank ≠ 0) &&
  selected p e.changes e.rows &&
  rootOf p e.rows == root &&
  batchAnchorDigest p.program p.genesis seq root e.target.bank == anchor &&
  SolanaFoldReceipt.check e.cut e.changes (beBytes 32 e.target.bank) &&
  Votor.receive (AlpenglowBlock.runChecks e.opening) s [] e.cert ⟨e.target, 0⟩ == some e.target

/-- Executable replay. The two child proofs and the last Join must give
exactly the cut checked above. An extracted cycle run can instead supply
`Cut.Proved` directly. -/
def replay (p : Params) (s : Votor.Schedule) (seq root anchor : Nat) (e : Evidence)
    (left right : Trace) (words : Array (BitVec 64)) : Bool :=
  match SolanaFoldReceipt.replay left right words with
  | none => false
  | some x => x.left == e.cut.left && x.right == e.cut.right && x.out == e.cut.out &&
      verify p s seq root anchor e

structure Authenticated (p : Params) (s : Votor.Schedule) (seq root anchor : Nat) (e : Evidence) : Prop where
  network : s.network = p.genesis
  slot : e.target.slot = seq
  seqBound : seq < 2 ^ 64
  bankBound : e.target.bank < 2 ^ 256
  bankLive : e.target.bank ≠ 0
  finalized : (Consensus.alpenglow (AlpenglowBlock.opensTargetIn [e.opening]) (fun _ _ => False)).Finalizes
    (s, []) (e.cert, ⟨e.target, 0⟩) seq (beBytes 32 e.target.bank)
  folded : Reached e.cut.out
  last : Last e.cut e.changes (beBytes 32 e.target.bank)
  size : 0 < e.rows.length ∧ e.rows.length ≤ 2 ^ depth
  distinct : (e.rows.map SlotRecord.address).Nodup
  images : ∀ a ∈ e.rows, 0 < a.lamports.toNat ∧
    a.data.toList.take 8 = "JSP2REV1".toUTF8.toList ∧ account p a ∈ post e.changes
  tree : above (slotLeaves p e.rows) depth 0 = root
  digest : batchAnchorDigest p.program p.genesis seq root e.target.bank = anchor

section
variable {p : Params} {s : Votor.Schedule} {seq root anchor : Nat} {e : Evidence}

theorem verify_sound (proof : e.cut.Proved) (ok : verify p s seq root anchor e = true) :
    Authenticated p s seq root anchor e := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨net, slot, small, bank, nz⟩, rows⟩, rt⟩, dig⟩, cut⟩, recv⟩ := ok
  obtain ⟨reached, last⟩ := SolanaFoldReceipt.last_of_proved proof cut
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at rows
  refine ⟨net, slot, small, bank, nz, ?_, reached, last, ⟨rows.1.1, rows.1.2.1⟩,
    rows.1.2.2, rows.2, (root_eq p e.rows).symm.trans rt, dig⟩
  rw [← slot]
  exact AlpenglowBlock.run_finalizes _ List.mem_cons_self recv

/-- A replay gives both halves of the check: the cut is proved, and the evidence holds for it. -/
theorem replay_checks {l r : Trace} {words : Array (BitVec 64)}
    (ok : replay p s seq root anchor e l r words = true) :
    e.cut.Proved ∧ verify p s seq root anchor e = true := by
  unfold replay at ok
  split at ok
  · contradiction
  · rename_i x eq
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨lft, rgt⟩, out⟩, checked⟩ := ok
    have same : x = e.cut := by
      cases x
      cases h : e.cut
      rw [h] at lft rgt out
      simp only [Cut.mk.injEq]
      exact ⟨lft, rgt, out⟩
    exact ⟨same ▸ SolanaFoldReceipt.replay_sound eq, checked⟩

theorem replay_sound {l r : Trace} {words : Array (BitVec 64)}
    (ok : replay p s seq root anchor e l r words = true) :
    Authenticated p s seq root anchor e :=
  verify_sound (replay_checks ok).1 (replay_checks ok).2

theorem Authenticated.inBank (h : Authenticated p s seq root anchor e)
    {a : SlotRecord} (mem : a ∈ e.rows) (sig : UInt64) (last : List UInt8) :
    a.InBank p (Root.block ⟨sig, last, e.changes⟩) := by
  obtain ⟨live, tag, img⟩ := h.images a mem
  exact ⟨live, tag, List.mem_map.mpr ⟨account p a, img, rfl⟩⟩

/-- The exact private words of any satisfying records trace open the
certified bank, up to a second opening of this one keyed compression. -/
theorem Authenticated.wprg (h : Authenticated p s seq root anchor e)
    {cfg : RecordsConfig} (prog : cfg.program = p.program) (gen : cfg.genesis = p.genesis)
    {w : Nat → BitVec 64} (sat : (solanaRecordsCircuit cfg).Sat
      (recordsPublicWords cfg seq root anchor 1#64) w) :
    RecordsStatementOk cfg p.program p.genesis seq root anchor ∧ recordsRootOf w = root ∧
    (bankHashOf w = e.target.bank ∨ Blake3Collides (configBlake3Key p.program p.genesis)
      (batchMsgWords root (bankHashOf w)) seq (batchMsgWords root e.target.bank) seq) := by
  have small : root < 2 ^ 256 := by
    rw [← h.tree, WhirOrderGate.depth, above]
    exact Jaune.U256.toNat_lt _
  have ha := batchAnchorDigest_lt p.program p.genesis seq root e.target.bank
  rw [h.digest] at ha
  unfold recordsPublicWords at sat
  rw [prog, gen] at sat
  obtain ⟨stmt, decoded, size, digest⟩ :=
    solanaRecordsCircuit_opens p.small.2.2.1 p.small.2.2.2.1 h.seqBound small ha sat
  refine ⟨stmt, decoded, ?_⟩
  rw [prog, gen] at digest
  by_cases same : bankHashOf w = e.target.bank
  · exact .inl same
  · exact .inr ⟨.inl (fun eq => same (batchMsgWords_inj small small size h.bankBound eq).2),
      h.seqBound, h.seqBound, anchorNatOfW8_inj (digest.trans h.digest.symm)⟩

/-- A nonzero leaf opened through the gate is the hash of a selected
post-image at the claimed index, unless two named Keccak inputs clash. -/
theorem Authenticated.leaf (h : Authenticated p s seq root anchor e)
    {leaf i : Nat} {sibs : List Nat} (nz : leaf ≠ 0) (small : leaf < 2 ^ 256)
    (bound : i < 2 ^ depth) (len : sibs.length = depth) (path : climbs leaf i sibs = root) :
    (∃ a, e.rows[i]? = some a ∧ account p a ∈ post e.changes ∧ leaf = recordLeaf (a.bytes p)) ∨
    Clash (pathBlocks leaf i sibs) (treeBlocks (slotLeaves p e.rows) 0 sibs.length i) := by
  have sizes : ∀ j, above (slotLeaves p e.rows) 0 j < 2 ^ 256 := by
    intro j
    rw [above, slotLeaves]
    cases e.rows[j]? with
    | none => exact Nat.pow_pos (by decide)
    | some a => exact Jaune.U256.toNat_lt _
  have atRoot : climbs leaf i sibs =
      above (slotLeaves p e.rows) (0 + sibs.length) (i / 2 ^ sibs.length) := by
    rw [Nat.zero_add, len, Nat.div_eq_of_lt bound, h.tree, path]
  rcases climbs_tree _ sibs 0 leaf i small sizes atRoot with eq | clash
  · rw [above, slotLeaves] at eq
    cases found : e.rows[i]? with
    | none => rw [found] at eq; exact (nz eq).elim
    | some a =>
      rw [found] at eq
      exact .inl ⟨a, rfl, (h.images a (List.mem_of_getElem? found)).2.2, eq⟩
  · exact .inr clash

#tooth wrong_slot : e.target.slot ≠ seq → verify p s seq root anchor e ≠ true := by
  intro ne ok
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ne ok.1.1.1.1.1.2.1

#tooth missing_image : ∀ a ∈ e.rows, account p a ∉ post e.changes →
    verify p s seq root anchor e ≠ true := by
  intro a mem missing ok
  simp only [verify, selected, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact missing (ok.1.1.1.1.2.2 a mem).2.2

end

#assert_std_axioms root_eq verify_sound replay_sound Authenticated.inBank Authenticated.wprg
  Authenticated.leaf wrong_slot missing_image

namespace Example

private def params : Params := ⟨1, 2, 0x3333, 0x4444, 0, 3, by decide⟩
private def outcome (key : UInt8) : SlotRecord :=
  ⟨Vector.replicate 32 key, 1, Vector.ofFn fun i =>
    "JSP2REV1".toUTF8.toList.getD i.val 0⟩
private def create (a : SlotRecord) : Change :=
  ⟨a.address.toList, none, some ⟨a.lamports, a.data.toList, false, word params.program⟩⟩

-- Two selected outcomes and a third change in the bank. A new root and
-- digest for an unselected image cannot make it a post-image.
private def rows := [outcome 1, outcome 2]
private def changes := (rows ++ [outcome 3]).map create

#guard selected params changes rows
#guard !selected params changes [outcome 1, outcome 1]
#guard !selected params changes [outcome 4]
#guard !selected params changes [{ outcome 1 with lamports := 2 }]
#guard !selected { params with program := 0, small := by decide } changes rows
#guard !selected params changes []
#guard
  let r := rootOf params rows
  let a := batchAnchorDigest params.program params.genesis 7 r sampleHonestBank
  traceCheck sampleConfig (recordsWitnessInputs sampleConfig 7 r a sampleHonestBank) 1#64 &&
    traceCheck sampleConfig (recordsWitnessInputs sampleConfig 7 (rootOf params rows.reverse)
      a sampleHonestBank) 0#64

end Example

end Dreggference.Evm.SolanaFoldRecords
