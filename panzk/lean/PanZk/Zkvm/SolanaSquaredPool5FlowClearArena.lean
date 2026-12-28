-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEpoch
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEntry

/-! Decode the *same* heap used by the ordered Machine verifier. Neither
the old table nor the list of edits is an independent argument. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex PanZk.Zkvm.SolanaSquared.Pool5Leg
open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Pool.GlobalNullifiers.Located (Edit)
open PanZk.Pool.SwapClear (Each)

set_option autoImplicit false

def oldBase (mem : Heap) (i : Nat) :=
  BitVec.ofNat 64 (firstOrder + orderCells * (mem 7#64).1.toNat + 5 * i)

-- Every other row begins at an odd cell. Use addition throughout.
def oldTable (mem : Heap) : Pending :=
  (List.range (mem 31#64).2.toNat).map fun i =>
    let p := oldBase mem i
    let a := mem p
    let b := mem (p + 1#64)
    let c := mem (p + 2#64)
    let d := mem (p + 3#64)
    ([a.1, a.2, b.1, b.2], ⟨c.1, c.2, d.1, d.2, (mem (p + 4#64)).1⟩)

def beforeAt (mem : Heap) : Before :=
  ⟨BitVec.ofNat 64 preFront, BitVec.ofNat 64 newFront,
   ⟨(mem 19#64).1.toNat, readD50 mem 20, (mem 19#64).2.toNat⟩, mem 24, oldTable mem⟩

def editAt (j : Nat) := firstOrder + (j / 2) * orderCells + 6 + 330 * (j % 2)

def decodeEdits (mem : Heap) : Nat → Nat → Nat → List Nat → List (Edit D50)
  | _, _, _, [] => []
  | j, depth, next, nf :: rest =>
    let d := if next = 2^depth then depth + 1 else depth
    shownEdit mem (editAt j) d nf :: decodeEdits mem (j+1) d (next+1) rest

def editsAt (mem : Heap) (P : Permutation) :=
  decodeEdits mem 0 (mem 19#64).1.toNat (mem 19#64).2.toNat (nfKeys mem P (orderRows mem P))

theorem decoded_keys (mem : Heap) (j depth next : Nat) (keys : List Nat) :
    (decodeEdits mem j depth next keys).map Edit.nf = keys := by
  induction keys generalizing j depth next with
  | nil => rfl
  | cons nf rest ih => rw [decodeEdits, List.map_cons, ih]; rfl

def fitsArena (mem : Heap) : Bool :=
  let n := (mem 7#64).1.toNat
  let depth := (mem 19#64).1.toNat
  let next := (mem 19#64).2.toNat
  decide (2 ≤ n ∧ n ≤ 48 ∧ 0 < (mem 18#64).2.toNat ∧ (mem 18#64).2.toNat ≤ 256 ∧
    (mem 18#64).1.toNat + n < 4^initialDepth ∧ startDepth ≤ depth ∧ depth ≤ maxDepth ∧
    0 < next ∧ next ≤ 2^depth ∧ (mem 31#64).2.toNat + n < 2^24 ∧
    (mem 23#64).1.toNat < 65536 ∧ (mem 23#64).2 = 0 ∧
    (mem 35#64).1.toNat < 65536 ∧ (mem 35#64).2 = 0 ∧
    recAt mem 36 = Dg.zero ∧ recAt mem 38 = Dg.zero)

def openedTable (mem : Heap) (P : Permutation) : Bool :=
  let ps := oldTable mem
  let expected := if ps.isEmpty then zeroD50 else pendingRoot P ps
  decide ((readD50 mem 32).words = expected.words) &&
    (List.range ps.length).all (fun i => (mem (oldBase mem i + 4#64)).2 == 0) &&
    ps.all (fun (_, c) => decide (c.tick.toNat < 128 ∧ 0 < c.price.toNat ∧ 0 < c.size.toNat ∧
      c.kBuy.toNat ≤ 256 ∧ c.kSell.toNat ≤ 256)) &&
    (ps.zip ps.tail).all (fun (x,y) => decide (keyBytes x.1 < keyBytes y.1))

def ctWords (r : SRec) := (dgAt r.carry 14).words

variable {mem : Heap} {rs ts : List SRec}

theorem row_values (h : Each (Agrees mem) rs ts) (P : Permutation) (f : Frame) (D : List Word) :
    rs.map (readSpend mem) = ts.map (readSpend mem) ∧ rs.map ctWords = ts.map ctWords ∧
    nfKeys mem P rs = nfKeys mem P ts ∧
    rs.all (receiptPins P f D) = ts.all (receiptPins P f D) := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨sp, ct, nf, pins⟩ := ih
    simp only [List.map_cons, List.all_cons, sp, ct, pins]
    simp only [nfKeys, List.flatMap_cons] at nf ⊢
    rw [nf]
    simp only [readSpend, publicAt, ctWords, receiptPins, receiptCtx, a.region, a.status, a.carry,
      true_and]
    rfl

theorem row_batch (h : Each (Agrees mem) rs ts) (P : Permutation) (f : Frame) (prev : Dg) :
    readBatch mem P f prev rs = readBatch mem P f prev ts := by
  induction h generalizing prev with
  | nil => rfl
  | cons a _ ih =>
    simp only [readBatch, Frame.accepts, a.region, a.status, a.carry, a.answer, ih]
    rfl

theorem row_frontier (h : Each (Agrees mem) rs ts) (P : Permutation) (f : Frame) (front : Word) :
    changeFrontier mem P f front rs = changeFrontier mem P f front ts := by
  unfold changeFrontier
  generalize (f.next, (frontierSpec P mem front f.next).1) = acc
  induction h generalizing acc with
  | nil => rfl
  | cons a _ ih => simp only [List.foldl_cons, publicAt, a.carry] at ih ⊢; exact ih _

theorem row_replay (h : Each (Agrees mem) rs ts) (H : Comp) (P : Permutation) (f : Frame) (b : Before)
    (args pre : Dg) (edits : List (Edit D50)) (l : PanZk.Pool.FlowOrderAdmission.Ladder)
    (s : PanZk.Pool.FlowCurve.FlowStepSchedule) (idx : Nat) (paid : Option Nat) :
    replayState H P mem f b args pre rs edits l s idx paid =
      replayState H P mem f b args pre ts edits l s idx paid := by
  obtain ⟨sp, _, nf, _⟩ := row_values h P f []
  have len : rs.length = ts.length := by simpa only [List.length_map] using congrArg List.length sp
  unfold replayState
  split <;> rename_i guard
  · rw [if_pos (by rw [← len, ← nf]; exact guard)]
    rw [row_batch h]
    congr 1
    funext digest
    congr 1
    funext u
    rw [sp]
    congr 1
    funext r
    dsimp only [afterView]
    rw [row_frontier h]
  · rw [if_neg (by rw [← len, ← nf]; exact guard)]

#assert_std_axioms decoded_keys row_values row_batch row_frontier row_replay

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
