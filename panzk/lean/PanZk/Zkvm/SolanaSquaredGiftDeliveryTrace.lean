-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliveryJoin
import PanZk.Zkvm.SolanaSquaredBook.Queries
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound

/-! Open the three public state entries. Locate both successful verifier
activations in the closing's own enabled lanes and compare every output
with the corresponding state entry. Add the receiver's finite list of
recomputed hash inputs to the rows of the three traces. -/

namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.TransparentDuplex (realSponge)
open Book Fold
open DirectoryFrame (rowQueries rowComp compression_of_rows)
open Closing (closingBook outOf Checked boundHead provenBlocks)

set_option autoImplicit false

/-- Use the wide record, including pre-root and arguments. -/
def entry (t : Trace) (abi : StateAbi) := recOfVals ((stateEntryRecord abi t.obl).map t.entry)

def publicOut (t : Trace) (abi : StateAbi) := (stateEntryOuts abi t.obl).map t.entry

abbrev arena (t : Trace) := heapOf t.arena

/-- Existing VM link, lane and wiring premises, specialized to a
successful state entry and the 12-round TurboSHAKE sponge. -/
structure StateTrace (book : SemBook) (t : Trace) (abi : StateAbi) (id : Nat) : Prop where
  costs : checkBookCosts book = true
  sat : ∀ l ∈ tableLanes t.tabs, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2
  links : t.LinksOk book
  sponge : ∀ io, t.spongeRel io → realSponge 12 0x1f io
  layout : t.stateAbi = some abi
  root : t.RootCopy (stateEntryRecord abi t.obl)
  enabled : t.entry entryWEn = BitVec.allOnes 64
  circuit : (stateEntryCircuit abi t.obl).Sat t.entry
  region : t.entry entryWRegion = BitVec.ofNat 64 id
  ok : t.entry entryWStatus = 0#64

variable {t : Trace} {book : SemBook} {abi : StateAbi} {id : Nat} {sp : SpongeRel}

theorem StateTrace.opened (tr : StateTrace book t abi id)
    (inc : ∀ io, t.spongeRel io → sp io) :
    BookSem book (arena t) sp (entry t abi) ∧ (entry t abi).region = BitVec.ofNat 64 id ∧
    (entry t abi).status = 0#64 ∧ dgAt (entrySettledRoots.map t.entry) 0 = post (arena t) (entry t abi) ∧
    publicOut t abi = outputs (arena t) (entry t abi) abi.nouts := by
  obtain ⟨l, hl, copy⟩ := copy_gives_root _ _ tr.root
  have en := congrArg List.head? copy
  simp [stateEntryRecord, entryRecord, CompiledSemRegion.record, tr.enabled] at en
  have sem := links_book_sound book (checkBookCosts_sound tr.costs) t tr.sat tr.links l hl en.symm
  rw [← copy] at sem
  refine ⟨bookSem_mono _ _ inc _ sem, ?_⟩
  have reads := arena_gives_entry t tr.links.arena
  rw [Trace.entryPorts, tr.layout] at reads
  obtain ⟨root, out⟩ := (stateEntry_reads abi t.obl t.entry tr.circuit (arena t) reads).2.1 tr.ok
  unfold entry
  rw [stateEntry_record, root]
  refine ⟨tr.region, tr.ok, rfl, ?_⟩
  simp only [publicOut, stateEntryOuts, outputs, List.map_map]
  exact List.map_congr_left fun i hi => out i (List.mem_range.mp hi)

/-- The verifier record has region and first argument zero, second
argument the base, the output pointer from the heap, and no carry.
Fuel is taken from that lane itself. -/
def verifierAt (t : Trace) (base : Word) (r : SRec) : SRec :=
  ⟨0#64, 0#64, base, r.fuelIn, (arena t (base + 4#64)).2, r.fuelOut, 0#64, []⟩

def verifies (t : Trace) (base : Word) (shape : Dg) : Bool :=
  decide (base.getLsbD 0 = false ∧ base.toNat < 2 ^ 32 ∧ dgS (outOf (arena t) base) 0 = shape) &&
    (tableLanes t.tabs).any fun l =>
      let r := recOfVals ((compile l.1).record.map l.2)
      decide (l.2 wEn = BitVec.allOnes 64 ∧ r = verifierAt t base r)

theorem StateTrace.checked (tr : StateTrace closingBook t abi id)
    (inc : ∀ io, t.spongeRel io → sp io) {base : Word} {shape : Dg}
    (ok : verifies t base shape = true) :
    Checked (BookSem closingBook (arena t) sp) (arena t) base shape := by
  unfold verifies at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨ptr, any⟩ := ok
  obtain ⟨even, low, name⟩ := of_decide_eq_true ptr
  obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp any
  obtain ⟨en, recEq⟩ := of_decide_eq_true hit
  have sem := links_book_sound closingBook (checkBookCosts_sound tr.costs) t tr.sat tr.links l hl en
  rw [recEq] at sem
  exact ⟨even, low, ⟨_, _, bookSem_mono _ _ inc _ sem⟩, name⟩

def recomputed (H : Comp) (u : Route) (d h : Heap) (dr : SRec) (p : Companion) : Queries :=
  chainInputs H Dg.zero u.names ++
  chainInputs H (boundHead 0#64) (provenBlocks (chain H u.names) u.config) ++
  chainInputs H Dg.zero (debit H u d dr) ++ chainInputs H Dg.zero (middle H u d h) ++
  chainInputs H Dg.zero (credit u d p) ++ chainInputs H Dg.zero (claims H u d h dr p) ++
  chainInputs H Dg.zero [chain H (credit u d p)]

theorem recomputed_covers {H : Comp} {Q : Asked} {u : Route} {d h : Heap} {dr : SRec} {p : Companion}
    (q : Covers Q (recomputed H u d h dr p)) :
    ChainIn H Q Dg.zero u.names ∧ ChainIn H Q (boundHead 0#64) (provenBlocks (chain H u.names) u.config) ∧
    Calls H Q u d h dr p := by
  unfold recomputed at q
  obtain ⟨q, left⟩ := q.split
  obtain ⟨q, all⟩ := q.split
  obtain ⟨q, third⟩ := q.split
  obtain ⟨q, second⟩ := q.split
  obtain ⟨q, first⟩ := q.split
  exact ⟨q.split.1.chain, q.split.2.chain, first.chain, second.chain, third.chain, all.chain, left.chain⟩

def rows (d h c : Trace) : SpongeRel := fun io => d.spongeRel io ∨ h.spongeRel io ∨ c.spongeRel io

abbrev debitAbi : StateAbi := ⟨4, 17⟩
abbrev helperAbi : StateAbi := ⟨4, 22⟩
abbrev closingAbi : StateAbi := ⟨8, 13⟩

def asked (u : Route) (d h c : Trace) (p : Companion) : Asked :=
  fun x y => rowQueries (rows d h c) x y ∨
    (x,y) ∈ recomputed (rowComp 0x1f) u (arena d) (arena h) (entry d debitAbi) p

/-- A local check on already verified state traces. Descriptor names
and the route are supplied by the application. A caller cannot substitute
a copied out-record from a disabled row. -/
def check (u : Route) (k : Payment) (d h c : Trace) (a b : Word) (n : Record) (p : Companion) : Bool :=
  decide (a ≠ b ∧ u.shape k ∈ u.names ∧ u.shape k ≠ Dg.zero ∧ u.shape k ≠ u.pin ∧
    u.graduate ≠ u.refund ∧ u.names.Nodup) &&
  verifies c a (u.shape k) && verifies c b u.pin &&
  matchesRun (outOf (arena c) a) (arena d) (entry d debitAbi) 17 &&
  matchesRun (outOf (arena c) b) (arena h) (entry h helperAbi) 22 &&
  agrees (rowComp 0x1f) u (arena d) (arena h) (entry d debitAbi) (entry h helperAbi) &&
  authentic k (arena d) n &&
  receipt (rowComp 0x1f) u (arena d) (arena h) (arena c) (entry d debitAbi) (entry c closingAbi) p

/-- Produce the premises of the joint receipt from the VM's trace
semantics. Every recomputed chain is accounted for in the query set.
The third public statement carries exactly one remaining claim. -/
theorem check_sound {u : Route} {k : Payment} {d h c : Trace} {a b : Word} {n : Record} {p : Companion}
    (dt : StateTrace (paymentBook u.pin k) d debitAbi 0)
    (ht : StateTrace helperBook h helperAbi 0)
    (ct : StateTrace closingBook c closingAbi Closing.entryId)
    (ok : check u k d h c a b n p = true) :
    Joined (rowComp 0x1f) (asked u d h c p) (keccakPerm 12) u k
      (arena d) (arena h) (arena c) (entry d debitAbi) (entry h helperAbi) (entry c closingAbi)
      n p (rows d h c) ∧
    publicOut c closingAbi =
      (⟨chain (rowComp 0x1f) [chain (rowComp 0x1f) (credit u (arena d) p)], Dg.zero, Dg.zero, 1#64⟩ : Ac).words ∧
    Children (rowComp 0x1f) (asked u d h c p) u k (arena d) (arena h) (arena c)
      (entry d debitAbi) (entry h helperAbi) (rows d h c) a b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, named, _⟩, v₁⟩, v₂⟩, one⟩, two⟩, agree⟩, auth⟩, final⟩ := ok
  have dIn : ∀ io, d.spongeRel io → rows d h c io := fun _ m => .inl m
  have hIn : ∀ io, h.spongeRel io → rows d h c io := fun _ m => .inr (.inl m)
  have cIn : ∀ io, c.spongeRel io → rows d h c io := fun _ m => .inr (.inr m)
  have real : ∀ io, rows d h c io → realSponge 12 0x1f io := by
    intro io r
    rcases r with r | r | r
    · exact dt.sponge io r
    · exact ht.sponge io r
    · exact ct.sponge io r
  have hs : IsComp (rowComp 0x1f) (asked u d h c p) (rows d h c) := by
    intro x y z r
    obtain ⟨e, q⟩ := compression_of_rows real x y z r
    exact ⟨e, .inl q⟩
  have hp : Book.IsPerm (keccakPerm 12) (rows d h c) :=
    fun x y hx hy r => isPerm_real 12 0x1f x y hx hy (real _ r)
  obtain ⟨ds, _, dok, _, _⟩ := dt.opened dIn
  obtain ⟨hs', _, hok, _, _⟩ := ht.opened hIn
  obtain ⟨cs, region, cok, _, outs⟩ := ct.opened cIn
  have cover : Covers (asked u d h c p)
      (recomputed (rowComp 0x1f) u (arena d) (arena h) (entry d debitAbi) p) := fun _ _ m => .inr m
  obtain ⟨names, key, q⟩ := recomputed_covers cover
  have kids : Children (rowComp 0x1f) (asked u d h c p) u k (arena d) (arena h) (arena c)
      (entry d debitAbi) (entry h helperAbi) (rows d h c) a b :=
    ⟨ct.checked cIn v₁, ct.checked cIn v₂, named, names, key, one, two⟩
  have joined := join_runs hs hp (by intro l _; simp [keccakPerm]) ds dok hs' hok cs region cok
    kids agree auth final q
  unfold receipt at final
  exact ⟨joined, outs.trans (of_decide_eq_true final).2.2, kids⟩

open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy word IsProof)
open PanZk.Zkvm.TransparentRun (Streams)

/-- Compare all the descriptor words with the caller's known descriptor.
Check the length against that fixed input before reading any variable
number of blocks from the proof heap. -/
def pinned (t : Trace) (base : Word) (shape : Dg) (ds : List Word) (child : Child) : Bool :=
  if 16 * ((word (arena t) (2 * base.toNat)).toNat % 4294967296) = ds.length then
    decide (readBy (arena t) base.toNat = ds) &&
    decide (shape = dgS (fun j => (nameOf 12 ds).getD j 0#64) 0) && describes ds child
  else false

def provenAt (t : Trace) (base : Word) (child : Child) : Prop :=
  ∃ s : Streams, IsProof child s ∧ ∀ j w, child.stated[j]? = some w →
    outOf (arena t) base (nameWords + j) = s 0 w

theorem pinned_proof {base : Word} {shape : Dg} {ds : List Word} {child : Child}
    (v : Checked (BookSem closingBook (arena t) (realSponge 12 0x1f)) (arena t) base shape)
    (m : pinned t base shape ds child = true) : provenAt t base child := by
  unfold pinned at m
  split at m
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at m
    exact (Closing.checked_proof v ds child m.2 m.1.2).resolve_left fun bad => bad.1 m.1.1
  · cases m

/-- With both expected descriptors and their children in hand, pin the
actual verifier programs as well as the two names and public statements. -/
def checkPinned (u : Route) (k : Payment) (d h c : Trace) (a b : Word) (n : Record) (p : Companion)
    (dd hd : List Word) (dc hc : Child) : Bool :=
  check u k d h c a b n p && pinned c a (u.shape k) dd dc && pinned c b u.pin hd hc

theorem checkPinned_sound {u : Route} {k : Payment} {d h c : Trace} {a b : Word} {n : Record} {p : Companion}
    {dd hd : List Word} {dc hc : Child}
    (dt : StateTrace (paymentBook u.pin k) d debitAbi 0)
    (ht : StateTrace helperBook h helperAbi 0)
    (ct : StateTrace closingBook c closingAbi Closing.entryId)
    (ok : checkPinned u k d h c a b n p dd hd dc hc = true) :
    Joined (rowComp 0x1f) (asked u d h c p) (keccakPerm 12) u k
      (arena d) (arena h) (arena c) (entry d debitAbi) (entry h helperAbi) (entry c closingAbi)
      n p (rows d h c) ∧ provenAt c a dc ∧ provenAt c b hc := by
  simp only [checkPinned, Bool.and_eq_true] at ok
  obtain ⟨joined, _, kids⟩ := check_sound dt ht ct ok.1.1
  have real : ∀ io, rows d h c io → realSponge 12 0x1f io := by
    intro io r
    rcases r with r | r | r
    · exact dt.sponge io r
    · exact ht.sponge io r
    · exact ct.sponge io r
  have lift := bookSem_mono closingBook (arena c) real
  exact ⟨joined, pinned_proof (kids.bound.mono lift) ok.1.2, pinned_proof (kids.paired.mono lift) ok.2⟩

#assert_std_axioms StateTrace.opened StateTrace.checked recomputed_covers check_sound pinned_proof checkPinned_sound
end PanZk.Zkvm.SolanaSquared.GiftDelivery
