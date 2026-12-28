-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OrderReceiptSound
import PanZk.Zkvm.SolanaSquaredNoteBoxReplay

/-!
# Receiving a public order statement

Check a supplied state trace of the separate program against the exact
entry selected by the caller. Compare each signed order ID, owner and
claim digest by position. The sequence, market and transaction come from
the receiver's context. The receiver is responsible for authenticating it.

A successful replay alone says nothing about which program the ledger
installed. The final theorem separately requires a checked closing call
and a matching descriptor at the orders position of a specified key list.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.OrderReceipt

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmLinks (Trace heapOf copy_gives_root)
open PanZk.Zkvm.SemVmField192 (rowless over192_of_rowless checked_links_sound192)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open Fold (dgS nameWords instAt preAt settledAt outsAt entryWord ordersKey)
open Pool5FlowClear (compress checkState state_checked traceRecord stateFor)
open GiftDelivery (arena pinned pinned_proof)
open Closing (OrdersSay closingBook)

set_option autoImplicit false

private theorem typed {α : SemTy} {id n : Nat} {name : String} {p : SemM (W α)} :
    (SemM.regionC id name 1 n p).ops.all rowless = true := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine List.all_eq_true.mpr fun op h => ?_
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

theorem compatible : BoundStateTrace.Compatible book := by
  constructor <;> intro s hs <;>
    simp only [book, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact over192_of_rowless typed | (change 1 ≤ 1 ∧ 1 < 2 ^ 64; decide)

/-- Each order on the public tape is represented by the corresponding
key and claim digest. The IDs are the wallet messages in the same order. -/
structure Expected where
  seq : Word
  asset : Word
  inst : Dg
  salt : Dg
  tx : Dg
  market : Dg
  owners : List Dg
  signed : List Dg
  legs : List Dg

def compared (x : Expected) (m : Heap) : Bool :=
  let os := ordersAt m
  decide (x.seq = seqAt m ∧ x.salt = saltAt m ∧ x.tx = txAt m ∧ x.market = poolAt m ∧
    x.asset = assetAt m ∧ x.owners = os.map Filled.key ∧
    x.signed = ids compress x.inst x.market x.asset os ∧
    x.legs = claims compress x.tx x.inst x.asset os)

/-- 15 header words, 4 arguments, 14 outputs. Compare the local return
pointer and remaining fuel too. The first four words of the caller's
record are the descriptor name, checked separately by `atCall`. -/
def matchesEntry (t : Trace) (s : Nat → Word) : Bool :=
  (List.range 33).all fun i => s (nameWords + i) == t.entry (entryWord 4 i)

#guard (List.range 33).map (entryWord 4) ==
  [1, 2, 3, 4, 8, 9, 10, 11, 5, 6, 7, 16, 17, 18, 19, 24, 25, 26, 27,
    31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57]

def replay (t : Trace) : Bool :=
  let r := traceRecord ordersAbi t
  decide (r.region = 0 ∧ r.arg0 = 0 ∧ r.arg1 = 0 ∧ r.fuelIn = 4294967296 ∧ r.status = 0) &&
    checkState book ordersAbi 0 t

def check (x : Expected) (t : Trace) (s : Nat → Word) : Bool :=
  decide (x.inst = dgS s (nameWords + instAt)) && matchesEntry t s &&
    compared x (arena t) && replay t

def queries (t : Trace) : Asked := DirectoryFrame.rowQueries (stateFor ordersAbi 0 t).spongeRel

variable {t : Trace} {s : Nat → Word} {x : Expected}

private theorem entry_eq (m : matchesEntry t s = true) (i : Nat) (hi : i < 33) :
    s (nameWords + i) = t.entry (entryWord 4 i) :=
  eq_of_beq (List.all_eq_true.mp m i (List.mem_range.mpr hi))

private theorem output_index (j : Nat) : entryWord 4 (outsAt + j) = sOut ordersAbi false j := by
  change entryWord 4 (19 + j) = 24 + 4 + 3 + 2 * j
  unfold entryWord
  repeat' split
  all_goals omega

/-- Preserve the actual query set when specializing the generic state
checker. In particular, `Receipt.agree` needs no global hash hypothesis. -/
private theorem run (ok : checkState book ordersAbi 0 t = true) :
    BookSem book (arena t) (stateFor ordersAbi 0 t).spongeRel (traceRecord ordersAbi t) ∧
      IsComp compress (queries t) (stateFor ordersAbi 0 t).spongeRel := by
  let T := stateFor ordersAbi 0 t
  simp only [checkState, Pool5FlowClear.TraceHashes.check_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨en, _⟩, copy⟩, rows⟩, good⟩, hash⟩ := ok
  have lanes := (checked_links_sound192 book compatible.field compatible.costs T
    (fun l hl => ⟨(rows l hl).1.1, (rows l hl).1.2, (rows l hl).2⟩)
    (BoundStateTrace.links_ok good)).1
  obtain ⟨m, hm, eq⟩ := copy_gives_root T _ copy
  have h0 := congrArg List.head? eq
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, en, T] at h0
  have sem := lanes m hm h0.symm
  rw [← eq, stateEntry_record] at sem
  refine ⟨sem, ?_⟩
  rw [← NoteBox.Replay.comp_eq]
  exact DirectoryFrame.compression_of_rows (BoundStateTrace.hashes_ok hash)

def publicOutputs (s : Nat → Word) := (List.range 14).map fun i => s (nameWords + (outsAt + i))

/-- One and the same ordered list witnesses the 33-word entry, all the
IDs supplied by the receiver, and every owner leg in that stretch. -/
theorem check_sound (ok : check x t s = true) :
    x.inst = dgS s (nameWords + instAt) ∧
    Receipt compress (queries t) x.inst (dgS s (nameWords + preAt)) (dgS s (nameWords + settledAt))
      (publicOutputs s) x.seq x.salt x.tx x.market x.asset (ordersAt (arena t)) ∧
    x.owners = (ordersAt (arena t)).map Filled.key ∧
    x.signed = ids compress x.inst x.market x.asset (ordersAt (arena t)) ∧
    x.legs = claims compress x.tx x.inst x.asset (ordersAt (arena t)) := by
  simp only [check, compared, replay, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨inst, m⟩, seq, salt, tx, market, asset, owners, signed, legs⟩,
    ⟨entry, _, _, _, status⟩, rows⟩ := ok
  obtain ⟨sem, hs⟩ := run rows
  obtain ⟨post, out⟩ := (state_checked compatible rows).2 status
  have r := semantics hs sem entry status
  have word := entry_eq m
  have args : x.inst = dgAt (traceRecord ordersAbi t).carry 4 :=
    inst.trans (Dg.ext (word 15 (by decide)) (word 16 (by decide)) (word 17 (by decide)) (word 18 (by decide)))
  have before : dgS s (nameWords + preAt) = dgAt (traceRecord ordersAbi t).carry 0 :=
    Dg.ext (word 4 (by decide)) (word 5 (by decide)) (word 6 (by decide)) (word 7 (by decide))
  have after : dgS s (nameWords + settledAt) = dgAt (entrySettledRoots.map t.entry) 0 :=
    Dg.ext (word 11 (by decide)) (word 12 (by decide)) (word 13 (by decide)) (word 14 (by decide))
  have outs : publicOutputs s =
      (List.range 14).map (spineWord (arena t) (arena t (traceRecord ordersAbi t).ret).2) := by
    apply List.map_congr_left
    intro j hj
    have lt := List.mem_range.mp hj
    rw [word (outsAt + j) (by unfold outsAt; omega), output_index, out j lt]
  refine ⟨inst, ?_, owners, signed, legs⟩
  rw [seq, salt, tx, market, asset, args, before, after, ← post, outs]
  exact r

theorem says (ok : check x t s = true) : OrdersSay compress (queries t) s := by
  obtain ⟨inst, r, _⟩ := check_sound ok
  rw [inst] at r
  exact .inl r.orders

/-- The ID at position i names exactly the signed record whose leg is at
that position, including when the only change is the order fee. -/
theorem leg_at (ok : check x t s = true) {i : Nat} {id : Dg} (atId : x.signed[i]? = some id) :
    ∃ o, (ordersAt (arena t))[i]? = some o ∧ o.Good compress (queries t) x.inst x.market x.asset ∧
      id = chain compress (o.blocks x.inst x.market x.asset) ∧ x.owners[i]? = some o.key ∧
      x.legs[i]? = some (chain compress (o.leg x.tx x.inst x.asset)) ∧
      (o.paid = 0#64 → o.lamports = 0#64 - o.fee ∧ o.tokens = 0#64) ∧
      (o.paid ≠ 0#64 → o.least.toNat ≤ o.paid.toNat) := by
  obtain ⟨_, r, owners, signed, legs⟩ := check_sound ok
  rw [signed, ids, List.getElem?_map] at atId
  cases h : (ordersAt (arena t))[i]? with
  | none => rw [h] at atId; cases atId
  | some o =>
    have good := r.good o (List.mem_of_getElem? h)
    rw [h, Option.map_some, Option.some.injEq] at atId
    refine ⟨o, rfl, good, atId.symm, ?_, ?_, ?_, good.enough⟩
    · rw [owners, List.getElem?_map, h]; rfl
    · rw [legs, claims, List.getElem?_map, h]; rfl
    · intro miss
      simp [Filled.lamports, Filled.tokens, miss]

/-- Check the descriptor at the selected base, with the caller's expected
key list. An arbitrary name or an old 4/14 statement alone is insufficient.
The parent trace and its key list require their own authentication. -/
def atCall (x : Expected) (t c : Trace) (base : Word) (keys : List Dg)
    (name : Dg) (ds : List Word) (child : Child) : Bool :=
  decide (keys[ordersKey]? = some name ∧ child.stated.length = 33) &&
    GiftDelivery.verifies c base name && pinned c base name ds child &&
    check x t (Closing.outOf (arena c) base)

/-- A separate state trace and a verified parent call agree on all
33 words of the child. The caller still needs the ledger to authorize
these keys and this stretch of the tape. This is no settlement rule. -/
theorem atCall_sound {c : Trace} {base : Word} {keys : List Dg} {name : Dg}
    {ds : List Word} {child : Child}
    (parent : GiftDelivery.StateTrace closingBook c GiftDelivery.closingAbi Closing.entryId)
    (ok : atCall x t c base keys name ds child = true) :
    keys[ordersKey]? = some name ∧
    Closing.Checked (BookSem closingBook (arena c) (realSponge 12 0x1f)) (arena c) base name ∧
    OrdersSay compress (queries t) (Closing.outOf (arena c) base) ∧
    child.stated.length = 33 ∧ ∃ stream : Streams, IsProof child stream ∧
      ∀ j < 33, ∃ w, child.stated[j]? = some w ∧ stream 0 w = t.entry (entryWord 4 j) := by
  simp only [atCall, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨key, size⟩, v⟩, pin⟩, recv⟩ := ok
  have call := parent.checked parent.sponge v
  obtain ⟨stream, proof, words⟩ := pinned_proof call pin
  refine ⟨key, call, says recv, size, stream, proof, fun j hj => ?_⟩
  have h : j < child.stated.length := by rwa [size]
  have atIndex : child.stated[j]? = some child.stated[j] := List.getElem?_eq_getElem h
  simp only [check, Bool.and_eq_true] at recv
  have m := recv.1.1.2
  exact ⟨_, atIndex, (words j _ atIndex).symm.trans (entry_eq m j hj)⟩

#assert_std_axioms compatible run check_sound says leg_at atCall_sound

end PanZk.Zkvm.SolanaSquared.Book.OrderReceipt
