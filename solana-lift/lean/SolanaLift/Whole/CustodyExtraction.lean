-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.CustodySettles
import SolanaLift.Whole.CustodyOpening
import PanZk.Zkvm.HiddenStatement

/-!
# From the plain custody trace to the statement of the accepted streams

For the one-batch room, `LastWireProof::of` uses a plain table. The entry carries the
pre-root and four vault words into region zero. The return cell names a root and a
twenty-word list. `settled` recovers the exact public frame from that execution.

`Rows` describes what still has to be extracted. In particular a successful opening
of one evaluation alone does not supply the wiring, the gate rows or the links.
This book checks its claims directly. Using a recursive span instead would require
extraction of its children and the proof relating their statements to the span.
-/

namespace SolanaLift.SolanaSquared.Whole

open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.HiddenSponge (turbo turbo_words)
open PanZk.Zkvm.TransparentRun (Streams)
open Dsig.BinField (bin192)
open Dsig.LastProof.Ext (Ext)

set_option autoImplicit false

namespace CustodyExtraction

open PanZk.Zkvm.SolanaSquared.Fold (entryWord varying)

/-- The binding owed by the binary verifier's wiring run. For the varying
words the trace is bound to the *wiring copy*, at a position the circuit
actually compares. For the five constants it is bound to the header.
See `Fold.shape`, `pin_entry_statement` and `wire_root_call` in the plain layout. -/
structure Pins (R : Room Ext) (S : Streams) (T : Trace) : Prop where
  enabled : T.entry entryWEn = BitVec.allOnes 64
  copy : T.RootCopy (stateEntryRecord custodyAbi false)
  fixed : ∀ i, i < 39 → i ∉ varying 39 → T.entry (entryWord 4 i) = S 0 (R.circuit.header + i)
  varies : ∀ i ∈ varying 39, ∃ w, (i, w) ∈ R.circuit.wiring ∧ T.entry (entryWord 4 i) = S 0 w

/-- The row and hash obligations for one and the same trace. The permutation
relation covers the 50-word aligned ports as well as the 12-word sponge rows. -/
structure Gates (T : Trace) : Prop where
  abi : T.stateAbi = some custodyAbi
  plain : T.obl = false
  entry : (stateEntryCircuit custodyAbi false).Sat T.entry
  lanes : ∀ l ∈ tableLanes T.tabs, l.1 ∈ custodyBook.srcs ∧
    (SemReg.compile l.1).circuit.Sat l.2
  hashed : ∀ io, T.spongeRel io → SpongeReal 12 0x1f io ∨ PermReal 12 io

/-- All row obligations, including the wiring to this stream. -/
structure Rows (R : Room Ext) (S : Streams) (T : Trace) : Prop extends Pins R S T, Gates T

/-- Include the trace's compression queries in the same set used for the ledger.
No global injectivity of the compression function is needed. -/
def Covered (Q : Asked) (T : Trace) : Prop :=
  ∀ a b r : Dg, T.spongeRel (a.words ++ b.words ++ r.words) → Q a b

variable {R : Room Ext} {stmt : List Nat} {S : Streams} {T : Trace} {Q : Asked}

/-- All 39 statement positions, including the two words private to the run. -/
theorem Pins.header (pins : Pins R S T) (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    (i : Nat) (hi : i < 39) : T.entry (entryWord 4 i) = S 0 (R.circuit.header + i) := by
  by_cases v : i ∈ varying 39
  · obtain ⟨w, hw, e⟩ := pins.varies i v
    exact e.trans (h.wiring i w hw).symm
  · exact pins.fixed i hi v

/-- Region, status and the public projection of the *actual entry wires*. -/
theorem Pins.frame (pins : Pins R S T) (room : CustodyRoom R custodyBookWords)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S) :
    T.entry entryWRegion = 0#64 ∧ T.entry entryWStatus = 0#64 ∧
    dgAt (entryPreRoots.map T.entry) 0 = dgIn stmt 4 ∧
    dgAt ((stateEntryArgs custodyAbi false).map T.entry) 0 = dgIn stmt 0 ∧
    dgAt (entrySettledRoots.map T.entry) 0 = dgIn stmt 8 ∧
    (stateEntryOuts custodyAbi false).map T.entry = (frameOf stmt).outs := by
  obtain ⟨key, pre, post, outs, reg, _, _, _, ok⟩ := h.custody room.shown room.order
  have words (i j n : Nat) (bound : i + n ≤ 39)
      (at_ : ∀ k, k < n → S 0 (R.circuit.header + (i + k)) = BitVec.ofNat 64 (stmt.getD (j + k) 0)) :
      ((List.range n).map fun k => T.entry (entryWord 4 (i + k))) =
        (List.range n).map fun k => BitVec.ofNat 64 (stmt.getD (j + k) 0) := by
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    exact (pins.header h _ (by omega)).trans (at_ k this)
  refine ⟨(pins.header h 0 (by decide)).trans reg, (pins.header h 10 (by decide)).trans ok, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun ws => dgAt ws 0) (words 4 4 4 (by decide) pre)
  · exact congrArg (fun ws => dgAt ws 0) (words 15 0 4 (by decide) (by simpa only [Nat.zero_add] using key))
  · exact congrArg (fun ws => dgAt ws 0) (words 11 8 4 (by decide) post)
  · exact words 19 12 20 (by decide) outs

/-- Equality on the public projection fixes every field, including the last two counters. -/
theorem frame_unique {x y : PanZk.Zkvm.SolanaSquared.Book.Settled} (e : x.words = y.words) : x = y := by
  cases x
  cases y
  simp only [Settled.words, Dg.words, List.cons_append, List.nil_append, List.cons.injEq,
    and_true, PanZk.Zkvm.SolanaSquared.Book.Settled.mk.injEq, Dg.ext_iff, and_assoc] at e ⊢
  exact e

/-- The existing anchor check rules out every extension-field operation.
The word circuit (including any integer multiplication) is still checked.
Thus no compatibility assumption between the three- and five-limb fields
is needed for any lane in this book. -/
theorem field_of_anchors {book : SemBook} {id : Nat} (ok : SemBookWP.checkBookAnchors book id = true)
    {src : SemSrc} (mem : src ∈ book.srcs) (w : Nat → Word) : (SemReg.compile src).FieldSat w := by
  simp only [SemBookWP.checkBookAnchors, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 src mem
  rw [SemBookFacts.scanRegionOps_lookupSafe, Bool.and_eq_true] at h
  have empty : (SemReg.run2 src).2 = SemReg.x0 := by
    rw [SemReg.run2_snd]
    exact SemDsl.foldl_stepX_x0_of_noField _ _ (List.all_eq_true.mp h.1) _
  apply fieldSat_of_empty
  · change (SemReg.run2 src).2.nslot = 0
    rw [empty]; rfl
  · change (SemReg.run2 src).2.bx = []
    rw [empty]; rfl

theorem Rows.comp (rows : Rows R S T) (covered : Covered Q T) : IsComp turbo Q T.spongeRel := by
  intro a b r hr
  have real := spongeReal_of_length (rows.hashed _ hr) (by simp [Dg.words])
  exact ⟨dg_of_words ((spongeReal_append rfl real).trans (turbo_words a b).symm), covered a b r hr⟩

theorem Rows.perm (rows : Rows R S T) : IsPerm (keccakPerm 12) T.spongeRel :=
  fun a b ha hb h => isPerm_real 12 0x1f a b ha hb (rows.hashed _ h)

/-- The signature regions use the same twelve rounds as the other aligned ports. -/
theorem Rows.perm12 (rows : Rows R S T) : MlDsaBook.IsPerm T.spongeRel := by
  intro a b ha hb h i hi
  rw [rows.perm a b ha hb h, keccakPerm, MlDsaBook.getD_range _ _ hi]
  exact Dsig.Compiler.SlabKeccak.keccakRounds_congr (fun j hj => ite_eq_left hj) 12 i hi

/-- The trace satisfying its rows and links yields the *particular* statement
of this acceptance, without any hypothesis about kernel actions or settlement. -/
theorem settled (room : CustodyRoom R custodyBookWords)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    (rows : Rows R S T) (covered : Covered Q T) (links : T.LinksOk custodyBook) :
    SettledBy turbo Q (keccakPerm 12) (dgIn stmt 4) (dgIn stmt 0) (frameOf stmt) := by
  obtain ⟨reg, ok, pre, key, post, outs⟩ := rows.toPins.frame room h
  have arena := arena_gives_entry T links.arena
  rw [Trace.entryPorts, rows.abi, rows.plain] at arena
  obtain ⟨s, hs, hp, ho⟩ := custodyBook_sound (rows.comp covered) rows.perm rows.perm12 false
    (heapOf T.arena) (tableLanes T.tabs)
    (fun l hl => by
      obtain ⟨src, sat⟩ := rows.lanes l hl
      exact ⟨src, sat, field_of_anchors custodyBook_anchors_ok src l.2⟩)
    (hExec_of_kinds _ (exec_gives_hLook T links.exec)
      (adjacent_gives_hExec T.tabs (adj_gives_AdjFact T.tabs links.adj))
      (static_gives_hExec T.tabs (static_gives_StaticFact custodyBook T.tabs links.static)))
    (arena_gives_hArena T links.arena)
    (hHash_of_kinds T.spongeRel _ (hash_gives_hLookHash T links.hash)
      (aligned_gives_hHash T.spongeRel T.tabs (compRec T) (aligned_gives_AlignedFact T links.aligned)))
    (table_gives_hTable T.tabs (table_gives_TableFact T.tabs links.table))
    T.entry rows.entry rows.enabled (copy_gives_root T _ rows.copy) arena reg ok
  rw [pre, key] at hs
  have eq : s = frameOf stmt := by
    apply frame_unique
    rw [settled_words hs, hp, post, ho, outs, Settled.words_outs] <;> rfl
  exact eq ▸ hs

open CustodyOpening (Site Member bits Installed)

open Dsig.Verifier.WiringSpec (Wiring)

/-- Pack the logical table in the plain layout. Index bits, then the bits of
each word, run low to high. This fixes the input to the trace decoder from
the same list member on which the claims hold. -/
noncomputable def packed (x : Site) (m : Member) (word : Nat) : Nat :=
  let tab := (TransparentClosingTiling.layout x.batch).logical (bits m)
  Dsig.Spine.bitsNat ((List.range 64).map fun b =>
    decide (tab ((List.range x.batch.claimVars).map (word * 64 + b).testBit) = Dsig.Piop.CommRingOps.one))

/-- The word indices that `pin_entry_statement` and `wire_root_call` put
in the compact wiring. `e` and `r` are the logical word offsets of the
entry and region zero segments. Other wiring constraints may coexist. -/
structure Placed (R : Room Ext) (S : Streams) (w : Wiring) (e r : Nat) : Prop where
  enabled : (e + entryWEn, (BitVec.allOnes 64).toNat) ∈ w.fixedWords
  fixed : ∀ i, i < 39 → i ∉ varying 39 →
    (e + entryWord 4 i, (S 0 (R.circuit.header + i)).toNat) ∈ w.fixedWords
  varies : ∀ i ∈ varying 39, ∃ j, (i, j) ∈ R.circuit.wiring ∧
    (e + entryWord 4 i, (S 0 j).toNat) ∈ w.fixedWords
  copied : ∀ p ∈ (stateEntryRecord custodyAbi false).zip (SemReg.compile settleSrc).record,
    (e + p.1, r + p.2) ∈ w.wordCopies

/-- Only the entry and lane-zero record words of the trace need to be
identified here. The verifier must establish the other lanes and links too. -/
structure AtWords (T : Trace) (W : Nat → Nat) (e r : Nat) : Prop where
  entry : ∀ j, j < stateEntryNumWords custodyAbi false → T.entry j = HiddenStatement.read W (e + j)
  first : ∃ lane rest, srcTab T.tabs T.root = some (settleSrc, lane :: rest) ∧
    ∀ j ∈ (SemReg.compile settleSrc).record, lane j = HiddenStatement.read W (r + j)

/-- Bitwise satisfaction of the plain wiring gives the entire wide root
copy and the bindings to the header and wiring streams. -/
theorem Placed.pins {w : Wiring} {e r : Nat} {W : Nat → Nat}
    (p : Placed R S w e r) (loc : AtWords T W e r) (hw : w.Holds (HiddenStatement.tableBits W)) :
    Pins R S T := by
  have fits : ∀ i, i < 39 → entryWord 4 i < stateEntryNumWords custodyAbi false := by decide
  refine ⟨(loc.entry entryWEn (by decide)).trans (HiddenStatement.fixed hw p.enabled), ?_, ?_, ?_⟩
  · obtain ⟨lane, rest, fst, atLane⟩ := loc.first
    rw [Trace.RootCopy, fst]
    refine HiddenStatement.map_zip T.entry lane _ _ ?_ (fun pair hp => ?_)
    · rw [record_length]
      kernel_decide
    · obtain ⟨he, hr⟩ := List.of_mem_zip hp
      have inside : ∀ j ∈ stateEntryRecord custodyAbi false, j < stateEntryNumWords custodyAbi false := by decide
      exact (loc.entry _ (inside _ he)).trans ((HiddenStatement.copied hw (p.copied pair hp)).trans (atLane _ hr).symm)
  · intro i hi hv
    exact (loc.entry _ (fits i hi)).trans (HiddenStatement.fixed hw (p.fixed i hi hv))
  · intro i hv
    obtain ⟨j, hj, he⟩ := p.varies i hv
    have hi := List.mem_range.mp (List.mem_filter.mp hv).1
    exact ⟨j, hj, (loc.entry _ (fits i hi)).trans (HiddenStatement.fixed hw he)⟩

/-- The outstanding extraction for this replay. The decoder takes the logical
table of a *single* list member. All the runs, the statement wiring and all links
must refer to its trace. The decoder and the correctness of the coprocessor
runs, off their own errors and subject to binding, are still owed.

In particular, `SemVmLinkChecks.Link.pointerCheck` counts independent column
coefficients. The verifier here (`TransparentLinks.bind`) draws one challenge
and uses powers. We require the link facts themselves. -/
def Reads (R : Room Ext) (S : Streams) (Q : Asked) (x : Site) (ms : List Member)
    (decode : (Nat → Nat) → Trace) : Prop :=
  (∀ prog ∈ R.progs, TransparentRun.accepts prog S) →
  (∀ i, i < 8 → S 0 (R.circuit.header - 8 + i) = custodyBookWords.getD i 0) →
  ∃ (w : Wiring) (e r : Nat), Placed R S w e r ∧
    ∀ m ∈ ms, x.AllTrue S m →
      let W := packed x m
      let T := decode W
      w.Holds (HiddenStatement.tableBits W) ∧ AtWords T W e r ∧ Gates T ∧ Covered Q T ∧ T.LinksOk custodyBook

/-- The two counts apply at different stages. The opening tests one point.
The batch tests the claims exported by all runs on the same logical table. -/
theorem reduce (room : CustodyRoom R custodyBookWords)
    (h : LastProofSteps.Whole R.progs R.circuit R.hashing stmt S)
    {x : Site} (site : Installed x R) {ms : List Member} (ev : x.ListEvidence S ms)
    {decode : (Nat → Nat) → Trace} (read : Reads R S Q x ms decode) :
    SettledBy turbo Q (keccakPerm 12) (dgIn stmt 4) (dgIn stmt 0) (frameOf stmt) ∨
      x.OpeningSmall S ms ∨ ∃ m ∈ ms, x.BatchSmall S m := by
  rcases site.reduce h ev with ⟨m, hm, truth⟩ | small
  · obtain ⟨w, e, r, placed, recover⟩ := read h.accepts (fun i hi => pinned_sound h.accepts (room.book i hi))
    obtain ⟨hw, loc, gates, covered, links⟩ := recover m hm truth
    exact .inl (settled room h ⟨placed.pins loc hw, gates⟩ covered links)
  · exact .inr small

end CustodyExtraction

open CustodyExtraction (Rows Covered)
open CustodyOpening (Site Member Installed)
open SolanaLift.LastProof (Bytes Plan copiedStatement statementWords)
open SolanaLift.Vault (Past_)
open SolanaLift.Vault.Clean (Settlement)
open Dsig.LastProof (memWord)

variable {P : Type} {R : Room Ext} {c : Check Ext P} {Q : Asked} {T : Trace}
    {x : Site} {ms : List Member} {decode : (Nat → Nat) → Trace}

/-- At a completed receipt the frame loses nothing to padding or 64-bit
truncation. For an arbitrary `List Nat` the reverse equality need not hold. -/
theorem MultiExecution.exact_frame {p : Plan} {I state : Bytes} {base : UInt64}
    (e : MultiExecution R c p I state base) :
    (frameOf c.stmt).words.map BitVec.toNat = c.stmt := by
  have len : c.stmt.length = 32 := by
    rw [e.statement]
    simp [copiedStatement, statementWords]
  rw [frameOf_words]
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hm := List.getElem_mem hi
  have bound : ∀ a ∈ c.stmt, a < 2 ^ 64 := by
    rw [e.statement]
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
    exact UInt64.toNat_lt _
  exact bound _ hm

/-- Direct elimination for a trace already extracted from this check. -/
theorem Check.not_groundless_of_extraction (room : CustodyRoom R custodyBookWords)
    (rows : Rows R (R.circuit.streams (memWord c.table)) T) (covered : Covered Q T) (links : T.LinksOk custodyBook) :
    ¬ c.Groundless turbo Q (keccakPerm 12) R :=
  fun h => h.2 (CustodyExtraction.settled room h.1 rows covered links)

/-- Apply at the third case of `MultiEvidence.settles_ledger`, `settled_ledger`
or `settled_claim`. All three use the streams of this very table. -/
theorem Check.Groundless.counted (bad : c.Groundless turbo Q (keccakPerm 12) R)
    (room : CustodyRoom R custodyBookWords) (site : Installed x R)
    (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode) :
    let S := R.circuit.streams (memWord c.table)
    x.OpeningSmall S ms ∨ ∃ m ∈ ms, x.BatchSmall S m :=
  (CustodyExtraction.reduce room bad.1 site ev read).resolve_left bad.2

/-- Preserve the outer verifier's errors separately. The successful case
includes both the vault's receipt-to-stream equalities and the book's frame. -/
theorem MultiEvidence.settled_frame {p : Plan} {I state : Bytes} {base : UInt64}
    {r : Past_} {program vault receipt : Dg} (e : MultiEvidence R c p I state base)
    (room : CustodyRoom R custodyBookWords) (same : ReceiptAt (r.before receipt) state base)
    (s : Settlement program r vault receipt) (site : Installed x R)
    (ev : x.ListEvidence (R.circuit.streams (memWord c.table)) ms)
    (read : CustodyExtraction.Reads R (R.circuit.streams (memWord c.table)) Q x ms decode) :
    let S := R.circuit.streams (memWord c.table)
    c.Unlucky R ∨ e.view.Broke ∨ x.OpeningSmall S ms ∨ (∃ m ∈ ms, x.BatchSmall S m) ∨
      SettledRun R custodyBookWords c.stmt r vault receipt S ∧
        (frameOf c.stmt).words.map BitVec.toNat = c.stmt ∧
        SettledBy turbo Q (keccakPerm 12) (dgIn c.stmt 4) (dgIn c.stmt 0) (frameOf c.stmt) := by
  rcases e.settled_run room same s with run | u | b
  · rcases CustodyExtraction.reduce room run.accepted site ev read with ok | opening | batch
    · exact .inr (.inr (.inr (.inr ⟨run, e.toMultiExecution.exact_frame, ok⟩)))
    · exact .inr (.inr (.inl opening))
    · exact .inr (.inr (.inr (.inl batch)))
  · exact .inl u
  · exact .inr (.inl b)

#assert_std_axioms CustodyExtraction.Pins.header CustodyExtraction.Pins.frame CustodyExtraction.frame_unique
  CustodyExtraction.field_of_anchors CustodyExtraction.Rows.comp CustodyExtraction.Rows.perm CustodyExtraction.Rows.perm12
  CustodyExtraction.Placed.pins CustodyExtraction.settled CustodyExtraction.reduce Check.not_groundless_of_extraction Check.Groundless.counted
  MultiExecution.exact_frame MultiEvidence.settled_frame

end SolanaLift.SolanaSquared.Whole
