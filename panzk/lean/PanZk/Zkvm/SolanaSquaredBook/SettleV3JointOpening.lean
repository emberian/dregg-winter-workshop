-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanHistory
import PanZk.Zkvm.CommitteeHandover

/-! Reference fixtures for the proposed joint preimage. No new vault path.
This checks the layout and placement, not the provenance of context, body
openings, records or keys. Those obligations remain with the leaf and the vault. -/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

set_option autoImplicit false

/-- Words 33 through 75. The raw V3 statement occupies words 1 through 32. -/
structure Opening where
  raw : Word
  first : Word
  past : Word
  consumed : Word
  trailIn : Dg
  trailOut : Dg
  linkIn : Dg
  linkOut : Dg
  installed : Dg
  epoch : Word
  committee : Dg
  encryption : Dg
  sealLog : Word
  mode : Word
  flow : Dg
  kept : Dg

def Opening.words (x : Opening) : List Word :=
  [x.raw, x.first, x.past, x.consumed,
   x.trailIn.a, x.trailIn.b, x.trailIn.c, x.trailIn.d,
   x.trailOut.a, x.trailOut.b, x.trailOut.c, x.trailOut.d,
   x.linkIn.a, x.linkIn.b, x.linkIn.c, x.linkIn.d,
   x.linkOut.a, x.linkOut.b, x.linkOut.c, x.linkOut.d,
   x.installed.a, x.installed.b, x.installed.c, x.installed.d, x.epoch,
   x.committee.a, x.committee.b, x.committee.c, x.committee.d,
   x.encryption.a, x.encryption.b, x.encryption.c, x.encryption.d,
   x.sealLog, x.mode, x.flow.a, x.flow.b, x.flow.c, x.flow.d,
   x.kept.a, x.kept.b, x.kept.c, x.kept.d]

/-- SSQJNT01 and the exact fields of the 608-byte Keccak-256 input, LE64. -/
def preimage (s : Settled) (x : Opening) : List Word :=
  0x3130544e4a515353#64 :: (s.words ++ x.words)

theorem size (s : Settled) (x : Opening) : (preimage s x).length * 8 = 608 := by
  have hx : x.words.length = 43 := by simp [Opening.words]
  simp only [preimage, List.length_cons, List.length_append, s.words_length, hx]

/-- Extract the suffix of a known full preimage. No parsing of untrusted bytes. -/
private def fields (w : List Word) : Opening :=
  ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0,
   dgAt w 4, dgAt w 8, dgAt w 12, dgAt w 16, dgAt w 20, w.getD 24 0,
   dgAt w 25, dgAt w 29, w.getD 33 0, w.getD 34 0, dgAt w 35, dgAt w 39⟩

private theorem readback (x : Opening) : fields x.words = x := by rfl

/-- Equality of preimages fixes every prior field, the records digest and
the unchanged V3 words. This makes no claim about equality of hashes. -/
theorem same {s t : Settled} {x y : Opening} (e : preimage s x = preimage t y) :
    s.words = t.words ∧ x = y := by
  have h : s.words ++ x.words = t.words ++ y.words := (List.cons.inj e).2
  obtain ⟨a, b⟩ := List.append_inj h (by rw [s.words_length, t.words_length])
  exact ⟨a, (readback x).symm.trans ((congrArg fields b).trans (readback y))⟩

def shape (x : Opening) : Bool :=
  decide (x.raw.toNat + 1 < 2^64 ∧ x.first.toNat < x.past.toNat ∧
    x.sealLog.toNat ≤ 8 ∧ x.mode.toNat ≤ 2 ∧ (x.mode = 0#64 ↔ x.flow = Dg.zero))

/-- Recheck the range of an actual proposed opening with the same comparison
as SpanHistory.history. The caller must separately authenticate the old cut. -/
def rangeOK (s : Settled) (x : Opening) (child : Dg) (ps : List Part) (read : Nat → Option Row) : Bool :=
  shape x &&
    check ⟨x.raw.toNat, x.first.toNat, s.pre, x.consumed.toNat⟩
      ⟨x.raw.toNat + 1, x.past.toNat, s.post, s.consumedTo.toNat⟩ s.vault x.installed child ps read

theorem exact_cut {s : Settled} {x : Opening} {child : Dg} {ps : List Part} {read : Nat → Option Row}
    (ok : rangeOK s x child ps read = true) :
    x.raw.toNat + 1 < 2^64 ∧ x.installed = child ∧
    x.past.toNat = x.first.toNat + ps.length ∧ s.post = lastRoot s.pre ps ∧
    s.consumedTo.toNat = x.consumed.toNat + (total ps).deposits.length ∧
    ∀ i, i < ps.length → read (x.first.toNat + i) = (rows s.vault x.first.toNat s.pre x.consumed.toNat ps)[i]? := by
  simp only [rangeOK, shape, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨good, c⟩ := ok
  obtain ⟨_, key, endAt, body⟩ := check_iff.mp c
  exact ⟨good.1, key, congrArg Cut.next endAt,
    congrArg Cut.root endAt, congrArg Cut.consumed endAt, body⟩

#tooth changed_input : ∀ (s t : Settled) (x y : Opening), x ≠ y → preimage s x ≠ preimage t y := by
  intro s t x y ne h
  exact ne (same h).2

#tooth wrong_width : ∀ (s : Settled) (x : Opening) child ps read,
    x.first.toNat + ps.length ≠ x.past.toNat → rangeOK s x child ps read = false := by
  intro s x child ps read ne
  exact Bool.eq_false_iff.mpr fun ok => ne (exact_cut ok).2.2.1.symm

#tooth controls :
    let z := Dg.zero
    let k : Dg := ⟨42, 1, 2, 3⟩
    let a : Opening := ⟨0, 0, 1, 0, z, k, z, k, k, 0, k, z, 0, 0, z, k⟩
    let b := { a with raw := 1, first := 1, past := 9, consumed := 1, trailIn := k, linkIn := k }
    shape a = true ∧ shape b = true ∧
    shape { b with past := 1 } = false ∧ shape { b with raw := 0xffffffffffffffff#64 } = false ∧
    shape { b with mode := 1 } = false ∧ shape { b with mode := 2 } = false ∧
    shape { b with flow := k } = false ∧ shape { b with mode := 3, flow := k } = false ∧
    shape { b with sealLog := 256 } = false ∧ shape { b with mode := 2, flow := k } = true := by
  decide

/-- Necessary conditions of the Windowed branch. The full descriptor and
the deal must still be opened against the installed predecessor. -/
def windowed (x : Opening) : Bool :=
  shape x && decide (x.mode = 1#64 ∧ 1 ≤ x.sealLog.toNat)

private def sample : Opening :=
  let k : Dg := ⟨42, 1, 2, 3⟩
  let z := Dg.zero
  ⟨0, 0, 2, 0, z, k, z, k, k, 0, k, z, 0, 0, z, k⟩

#tooth missing_window :
    let x := { sample with mode := 1, flow := sample.installed }
    shape x = true ∧ windowed x = false ∧
      windowed { x with sealLog := 1, encryption := sample.installed } = true ∧
      shape { x with mode := 2 } = true := by decide

/-- The header schedule can stay at epoch zero while the custody
schedule rolls. Require both actual schedules and the absolute number. -/
def scheduled (headers custody : CommitteeHandover.Shares) (x : Opening) (j headerEpoch : Nat) : Bool :=
  decide (x.first.toNat ≤ j ∧ j < x.past.toNat ∧ headers.epochOf j = headerEpoch ∧
    custody.epochOf j = x.epoch.toNat)

#tooth different_schedules :
    let voting : CommitteeHandover.Shares := ⟨2^64-1, 1, by decide, by decide⟩
    let custody : CommitteeHandover.Shares := ⟨2, 2, by decide, by decide⟩
    let second := { sample with first := 2, past := 4, epoch := 1 }
    scheduled voting custody sample 1 0 = true ∧ scheduled voting custody second 2 0 = true ∧
    scheduled voting voting second 2 0 = false ∧ scheduled voting custody second 2 1 = false ∧
    scheduled voting custody { second with epoch := 0 } 2 0 = false := by decide

#tooth different_trail : ∀ (s : Settled) (x : Opening) (trail : Dg), trail ≠ x.trailOut →
    preimage s { x with trailOut := trail } ≠ preimage s x := by
  intro s x trail ne h
  exact ne (congrArg Opening.trailOut (same h).2)

/-- Compare both orderings against one statement and the same cut. -/
def Compared (s : Settled) (a b : Dg) (x : Crossing) : Prop :=
    let d : Left := { deposits := [x], acts := 1 }
    let early : List Part := [⟨a, d⟩, ⟨s.post, { acts := 1 }⟩]
    let late : List Part := [⟨b, { acts := 1 }⟩, ⟨s.post, d⟩]
    let read := fun (ps : List Part) (i : Nat) => (rows s.vault 0 s.pre 0 ps)[i]?
    let matchesRows := rangeOK s sample sample.installed
    (total early).deposits = (total late).deposits ∧ (total early).exits = (total late).exits ∧
    matchesRows early (read early) = true ∧ matchesRows late (read late) = true ∧
    matchesRows early (read late) = false ∧ matchesRows late (read early) = false

private theorem comparison (s : Settled) (a b : Dg) (x : Crossing) (one : s.consumedTo = 1) :
    Compared s a b x := by
  unfold Compared
  intro d early late read matchesRows
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [early, late, d, total, Left.add]
  · simp [early, late, d, total, Left.add]
  · simp only [matchesRows, rangeOK, Bool.and_eq_true]
    refine ⟨by decide, check_iff.mpr ⟨Nat.succ_pos _, rfl, ?_, fun i _ => ?_⟩⟩
    · rw [one]; rfl
    · rw [show sample.first.toNat = 0 from rfl, Nat.zero_add]
      rfl
  · simp only [matchesRows, rangeOK, Bool.and_eq_true]
    refine ⟨by decide, check_iff.mpr ⟨Nat.succ_pos _, rfl, ?_, fun i _ => ?_⟩⟩
    · rw [one]; rfl
    · rw [show sample.first.toNat = 0 from rfl, Nat.zero_add]
      rfl
  · apply Bool.eq_false_iff.mpr
    intro ok
    have e := (exact_cut ok).2.2.2.2.2 0 (by change 0 < 2; decide)
    exact (by decide : (some 0 : Option Nat) ≠ some 1) (congrArg (Option.map Row.inbox) e)
  · apply Bool.eq_false_iff.mpr
    intro ok
    have e := (exact_cut ok).2.2.2.2.2 0 (by change 0 < 2; decide)
    exact (by decide : (some 1 : Option Nat) ≠ some 0) (congrArg (Option.map Row.inbox) e)

/-- Put one deposit in the first or the second of two headers. Both
kernel runs reach the very same state and consume one entry. The rows
match their respective openings and fail when exchanged. Context bytes
in sample are placeholders for this projection test only. -/
#tooth swapped_history :
    ∀ (H : Comp) (vault : Dg),
    let r : Record := ⟨0#64, 0#64, Dg.zero, 5#64, Dg.zero, Dg.zero, 0#64, Dg.zero⟩
    let cfg := { Example.cfg with
      bridged := fun a => a == native
      deposits := [depositOf H r] }
    let start := { Example.start with accounts := [] }
    let m := Mempool.take cfg (fun _ _ => none) start (depositOf H r)
    let n := { start with slot := start.slot + 1 }
    let t := { m with slot := m.slot + 1 }
    let s : Settled := ⟨vault, rootOf H start, rootOf H t, Dg.zero, exitRoot keccakF24 vault [],
      0, 0, sample.committee, linked keccakF24 Dg.zero [r], 1, 0⟩
    spanDepositOf H r = depositOf H r ∧
    applyAll cfg Example.be start [.deposit, .tick] = some t ∧
    applyAll cfg Example.be start [.tick, .deposit] = some t ∧ t.inbox = 1 ∧
    Compared s (rootOf H m) (rootOf H n) (spanCrossing H r) := by
  intro H vault r cfg start m n t s
  refine ⟨?_, ?_, ?_, ?_, comparison _ _ _ _ rfl⟩
  · apply spanDepositOf_of_no_call
    exact fun h => (by decide : 0#64 &&& 0xffffffff#64 ≠ 1#64) h.2
  · rfl
  · rfl
  · have keep : Mempool.Keeps (fun _ _ => none) := fun _ _ _ e => nomatch e
    change (Mempool.take cfg (fun _ _ => none) start (depositOf H r)).inbox = 1
    rw [Mempool.take_inbox keep]
    rfl

#assert_std_axioms size same exact_cut changed_input wrong_width controls missing_window
  different_schedules different_trail swapped_history

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
