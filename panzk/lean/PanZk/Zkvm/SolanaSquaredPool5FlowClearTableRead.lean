-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTableRows

/-! The projection carried by the two-order observer. The statement fixes
the exact counts as well as the powers of two used by the placement.
Select the complete heap and all the lanes of regions 0, 9, 10 and 11.
No other region is filled with zeros or given invented calls. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmLinks (heapOf lg)
open PanZk.Zkvm.HiddenPointer (hostWord tgtWord)
open PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenLayoutWf
open PanZk.Zkvm.HiddenBookSound (readTab readTrace)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg dgAt)
open PanZk.Zkvm.SolanaSquared.Fold (entryWord)
open PanZk.Zkvm.HiddenTiled (Key)
open PanZk.Zkvm.TransparentMachine (entrySrc)

set_option autoImplicit false

def logs := [1,16,9,11,2,14,19,10,3,1,0,1]
def room : Plain.Room := ⟨logs.map some, 22, 4, none⟩
def shape := room.shape ordersAbi ordersId

/-- SemTraceShape::write_statement_words, including the unrounded tile
counts. Neither the trace nor the order submitter chooses this room. -/
def counts : List Word :=
  [2,36120,314,1962,4,13790,271534,958,6,2,1,2,2901678,12]

def shapeWords : List Word :=
  [12] ++ logs.map (BitVec.ofNat 64) ++ [22,4,BitVec.allOnes 64,0,1] ++ counts

/-- OrderBook::DIGEST in little-endian words, then domain and rounds. -/
def identity : List Word :=
  [0x286206e5aedaefa7,0xe4877d93b171e494,0x1c77d122c3fb851b,
   0x38dac5a4b04e4d39,0x80b26be1e2396606,0xc7f0db6a8377942c,31,12]

/-- The statement uses the digest of the emitted state book (SVS1).
The ordinary bound wrapper uses a different ABI. -/
def program (b : SemBook) : List Word :=
  let bs := encodeStateBook b ordersAbi
  let hash := Dsig.Emit.turboShake256List bs.data.toList SemVmBookDigest.bookDomain
    SemVmBookDigest.digestBytes
  ((List.range 6).map fun i => Book.leWord ((hash.drop (8*i)).take 8)) ++ [31,12]

def publicWords (entry : Row) :=
  (List.range 19).map fun i => entry (entryWord 4 i)

def statement (entry : Row) := identity ++ publicWords entry ++ shapeWords

theorem statement_length (entry : Row) : (statement entry).length = 59 := by
  simp [statement, publicWords, identity, shapeWords, logs, counts]

theorem same_entry {a b : Row} (h : statement a = statement b) :
    ∀ i < 19, a (entryWord 4 i) = b (entryWord 4 i) := by
  have e : publicWords a = publicWords b := by
    unfold statement at h
    exact List.append_cancel_left (List.append_cancel_right h)
  intro i hi
  have atI := congrArg (fun l => l[i]?) e
  simpa [publicWords, hi] using atI

/-- A projection is indexed in physical lane order. The second
component of each pair is the next padded lane of the same region. -/
structure Input where
  entry : Row
  mem : Heap
  rows : Rows
  aux : HiddenTiled.Key → Row

def view (t : SemVmLinks.Trace) (aux : HiddenTiled.Key → Row) : Input :=
  let lane := fun i u => ((t.tabs[i]?.map Prod.snd).getD []).getD u (fun _ => 0)
  ⟨t.entry, heapOf t.arena,
    ⟨lane 10 0, ⟨lane 11 0, lane 11 1⟩, ⟨lane 9 0, lane 9 1⟩, ⟨lane 0 0, lane 0 1⟩⟩, aux⟩

/-- A word source at the full logical indices, with a reader for the
selected auxiliary segments. The caller can deliver just those ranges. -/
abbrev Source := Nat → Nat

def cell (g : Geom) (w : Source) (j : Nat) : Word × Word :=
  (BitVec.ofNat 64 (w (tgtWord g.nv (g.arena.logK-1) (arenaPart g) 0 j)),
   BitVec.ofNat 64 (w (tgtWord g.nv (g.arena.logK-1) (arenaPart g) 1 j)))

def memory (g : Geom) (w : Source) : Heap := fun i =>
  if i.toNat < 2^(g.arena.logK-1) then cell g w i.toNat else (0,0)

@[noinline] private def share {α β : Type} (x : α) (k : α → β) := k x

def lane (g : Geom) (w : Source) (src : SemSrc) (lv u : Nat) : Row :=
  share (⟨lv, wordVars (compile src), g.sel src, []⟩ : HiddenAligned.AHost) fun h =>
    fun j => BitVec.ofNat 64 (w (hostWord g.nv h j u))

def read (g : Geom) (w : Source) (aux : HiddenTiled.Key → Row) : Input :=
  let entry := share (⟨0, lg (stateEntryNumWords ordersAbi false), g.arena.esel, []⟩ :
    HiddenAligned.AHost) fun h => fun j => BitVec.ofNat 64 (w (hostWord g.nv h j 0))
  let pair := fun src => (⟨lane g w src 1 0, lane g w src 1 1⟩ : Pair Row)
  ⟨entry, memory g w, ⟨lane g w ordersRegion 0 0, pair walkRegion,
    pair spendRegion, pair entrySrc⟩, aux⟩

private theorem get_lane (g : Geom) (w : Source) (src : SemSrc) (lv i : Nat) (lt : i < 2^lv) :
    ((readTab g w src lv).2.getD i (fun _ => 0)) = lane g w src lv i := by
  simp [readTab, List.getD_eq_getElem?_getD, lt, lane, share]

private theorem get_heap (g : Geom) (w : Source) :
    heapOf (readTrace g spendBook shape w).arena = memory g w := by
  funext a
  change ((List.range (2 ^ (g.arena.logK-1))).map (cell g w)).getD a.toNat (0#64,0#64) = _
  by_cases h : a.toNat < 2 ^ (g.arena.logK-1)
  · simp [memory, h, List.getD_eq_getElem?_getD]
  · simp [memory, h, List.getD_eq_getElem?_getD]

/-- The selected entry, both lanes of each selected pair, root lane
and *every* arena cell are exactly those read by the full receiver.
No premise about an accepted table, its layout or its contents. -/
theorem read_eq (g : Geom) (w : Source) (aux : HiddenTiled.Key → Row) :
    read g w aux = view (readTrace g spendBook shape w) aux := by
  unfold view
  rw [get_heap]
  have tabs : (readTrace g spendBook shape w).tabs = HiddenBookSound.readTabs g w spendBook.srcs shape.lvs := rfl
  rw [tabs]
  simp only [HiddenBookSound.readTabs, spendBook, TransparentMachine.machineBook, shape, room,
    logs, Plain.Room.shape, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, List.filterMap_cons, List.filterMap_nil, Option.map_some,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [get_lane g w _ 0 0 (by decide), get_lane g w _ 1 0 (by decide), get_lane g w _ 1 1 (by decide)]
  rfl

/-! ## Link pointers of the projected callers

The arena has 2^21 cells and the lookup sponge 16 rows. The one-bit
call targets are the two verifier entries (width 8) and the two walk
nodes (width 26). At width 34 the 65536 padded rows of digestSrc
precede the two spend rows. Check every digit of each pointer, including
the canonical reference to zero on a disabled port. -/

open PanZk.Zkvm.HiddenPointer (PLay)
open PanZk.Zkvm.HiddenLayoutWf (chunkWidths)
open Dsig.Piop.PointerLink (entryVarsOf)

private def target (widths : List Nat) : PLay :=
  ⟨0, [], false, chunkWidths (entryVarsOf widths), []⟩

def points (widths : List Nat) (x : Word) (j : Nat) : Bool :=
  let l := target widths
  Plain.denotes l x.toNat j && decide (x.toNat < 2 ^ l.off l.d)

private def zeroTail (row : Row) (used size : Nat) :=
  (List.range (size-used)).all fun i => row (used+i) == 0

private def clean (w : Row) (used : Nat) := zeroTail w used (2 ^ lg used)

def arenaPointers (ports : List Port) (row ptr : Row) : Bool :=
  clean ptr ports.length && ports.zipIdx.all fun (p,k) =>
    match p.addr with
    | none => false
    | some a => points [21] (ptr k) (if (row p.en).getLsbD 0 then (row a).toNat else 0)

def lookupHashes (ports : List Port) (row ptr table : Row) : Bool :=
  clean ptr ports.length && ports.zipIdx.all fun (p,k) =>
    let raw := (ptr k).toNat
    let j := (Plain.pointer (target [4]) raw).toNat
    points [4] (ptr k) j &&
      (if (row p.en).getLsbD 0 then
        decide ((List.range 12).map (fun i => table (16*j+i)) = p.vals.map row)
      else j == 0)

def Pair.orient {α : Type} (p : Pair α) (swap : Bool) : Pair α :=
  if swap then ⟨p.b,p.a⟩ else p

/-- Sort each pair only for the call tree. Lookups into the pointer
segments use physical row numbers. -/
structure Order where
  walk : Bool
  spend : Bool
  machine : Bool

def Input.order (v : Input) : Order :=
  let base := (v.mem 806#64).1
  ⟨v.rows.walk.a wArg0 != 806, v.rows.spend.a (wCarry 0) != base, v.rows.machine.a wArg1 != base⟩

def Input.sorted (v : Input) : Rows :=
  let s := v.order
  ⟨v.rows.root, v.rows.walk.orient s.walk, v.rows.spend.orient s.spend,
    v.rows.machine.orient s.machine⟩

def Input.pointers (v : Input) :=
  let s := v.order
  let wi := s.walk.toNat
  let si := s.spend.toNat
  let mi := s.machine.toNat
  let aux := v.aux
  let walk := aux (.execPtr 26 11)
  let spend := aux (.execPtr 34 11)
  let machine := aux (.execPtr 8 9)
  points [1] (aux (.execPtr 26 10) 0) wi &&
  points [1] (walk wi) (1 - wi) && points [1] (walk (1 - wi)) 0 &&
  points [16,1] (spend wi) (65536+si) &&
  points [16,1] (spend (1 - wi)) (65536+(1 - si)) &&
  points [1] (machine si) mi && points [1] (machine (1 - si)) (1 - mi)

def Input.links (v : Input) :=
  let aux := v.aux
  let tab := aux .sponge
  let ports := fun src (rs : Pair Row) =>
    let c := compile src
    let ps := c.arenaPorts
    let addr := aux (.arenaPtr src.regionId)
    clean rs.a c.circuit.numWords && clean rs.b c.circuit.numWords &&
    arenaPointers ps rs.a addr &&
      arenaPointers ps rs.b (fun i => addr (2 ^ lg ps.length + i))
  let hash := (compile spendRegion).lookupHashPorts
  let q := aux (.hashPtr 9)
  v.pointers && clean v.entry (stateEntryNumWords ordersAbi false) &&
    clean v.rows.root (compile ordersRegion).circuit.numWords &&
    arenaPointers (stateEntryArenaPorts ordersAbi false) v.entry (aux .entryPtr) &&
    arenaPointers (compile ordersRegion).arenaPorts v.rows.root (aux (.arenaPtr 10)) &&
    ports walkRegion v.rows.walk && ports spendRegion v.rows.spend && ports entrySrc v.rows.machine &&
    lookupHashes (compile ordersRegion).lookupHashPorts v.rows.root (aux (.hashPtr 10)) tab &&
    lookupHashes hash v.rows.spend.a q tab &&
    lookupHashes hash v.rows.spend.b (fun i => q (2 ^ lg hash.length + i)) tab &&
    (List.range 16).all fun j =>
      let atSlot := fun i => tab (16*j+i)
      zeroTail atSlot 12 16 && (decide (j < 12) || zeroTail atSlot 0 8) &&
        TraceHashes.sponge ((List.range 12).map atSlot)


/-! ## Contiguous ranges in the Rust callback

The offsets below are checked against the compiled book at load time.
An entry or lane uses the exact low bits selected by hostWord. In
particular the root copy is not a reconstruction from the sidecar. -/

abbrev Part := HiddenTiled.Key × Nat × Nat

def blocks : List Part :=
  [(.entry,168476800,32), (.region 0,168475648,256), (.region 9,168472576,1024),
   (.region 10,168427520,16384), (.region 11,168476160,256), (.sponge,168476416,256),
   (.entryPtr,168476904,4), (.arenaPtr 0,168476832,16), (.arenaPtr 9,168476672,128),
   (.arenaPtr 10,168474624,1024), (.arenaPtr 11,168476864,16),
   (.hashPtr 9,168476880,8), (.hashPtr 10,168476888,8), (.execPtr 8 9,168476920,2),
   (.execPtr 26 10,168476928,1), (.execPtr 26 11,168476922,2), (.execPtr 34 11,168476926,2)]

def arenaBlock : Part := (.arena,159383552,4194304)

def positions (r : Plain.Room) :=
  let (ranges,n) := r.ranges spendBook ordersAbi ordersId
  decide (n = 268435456 ∧ (∀ block ∈ arenaBlock :: blocks, block ∈ ranges))

/-- The 17 segments arrive consecutively in the indicated order in
table.bin. The arena is the complete first field of orders.bin. -/
abbrev Slices := HiddenTiled.Key → Row

def unpack (arena table : Row) : Slices :=
  let parts := blocks.foldl (fun (s : Nat × List (HiddenTiled.Key × Row)) b =>
    (s.1 + b.2.2, (b.1, fun i => if i < b.2.2 then table (s.1+i) else 0) :: s.2)) (0,[])
  fun k => if k = .arena then arena else (parts.2.lookup k).getD (fun _ => 0)

def chunkRow (seg : Row) (bits u : Nat) : Row :=
  fun i => seg (i % 2^bits + 2^bits * u)

/-- Materialize widths outside the indexing closures. In the interpreter,
a partial application of a row reader can recompile a region per wire. -/
@[noinline] private def withWidths (parts : Slices) (root walk spend machine : Nat) : Input :=
  let pair := fun id width =>
    let atRow := chunkRow (parts (.region id)) width
    (⟨atRow 0, atRow 1⟩ : Pair Row)
  let arena := parts .arena
  ⟨chunkRow (parts .entry) (lg (stateEntryNumWords ordersAbi false)) 0,
    (fun i => if i.toNat < 2^21 then (arena (2*i.toNat), arena (1+2*i.toNat)) else (0,0)),
    ⟨chunkRow (parts (.region 10)) root 0, pair 11 walk, pair 9 spend, pair 0 machine⟩, parts⟩

def packed (parts : Slices) : Input :=
  withWidths parts (wordVars (compile ordersRegion)) (wordVars (compile walkRegion))
    (wordVars (compile spendRegion)) (wordVars (compile entrySrc))

/-- The offsets for entry, arena and lanes are taken directly from
the ordinary table reader. The remaining segments have fixed ranges. -/
def cut (g : Geom) (w : Source) : Slices :=
  let entry := hostWord g.nv ⟨0, lg (stateEntryNumWords ordersAbi false), g.arena.esel, []⟩ 0 0
  let arena := tgtWord g.nv (g.arena.logK-1) (arenaPart g) 0 0
  let base := fun (s : SemSrc) lv => hostWord g.nv ⟨lv,wordVars (compile s),g.sel s,[]⟩ 0 0
  let start : HiddenTiled.Key → Nat
    | .entry => entry
    | .arena => arena
    | .region 0 => base entrySrc 1
    | .region 9 => base spendRegion 1
    | .region 10 => base ordersRegion 0
    | .region 11 => base walkRegion 1
    | k => ((blocks.lookup k).getD (0,0)).1
  fun k i => BitVec.ofNat 64 (w (start k + i))

private theorem indexed (g : Geom) (w : Source) (h : HiddenAligned.AHost) (u : Nat) :
    chunkRow (fun i => BitVec.ofNat 64 (w (hostWord g.nv h 0 0 + i))) h.wv u =
      (fun i => BitVec.ofNat 64 (w (hostWord g.nv h i u))) := by
  funext i
  simp only [chunkRow, hostWord, Nat.zero_mod, Nat.zero_add, Nat.mul_add]
  rw [Nat.add_comm _ (_ + _), Nat.add_assoc]

private theorem packed_lane (g : Geom) (w : Source) (s : SemSrc) (lv u : Nat) :
    chunkRow (fun i => BitVec.ofNat 64
      (w (hostWord g.nv ⟨lv,wordVars (compile s),g.sel s,[]⟩ 0 0 + i)))
      (wordVars (compile s)) u = lane g w s lv u :=
  indexed g w ⟨lv,wordVars (compile s),g.sel s,[]⟩ u

private theorem flat_cell (g : Geom) (w : Source) (i : Nat) :
    (cut g w .arena (2*i), cut g w .arena (1+2*i)) = cell g w i := by
  simp [cut, cell, tgtWord, arenaPart, List.getD, Nat.add_comm, Nat.mod_one, Nat.add_assoc,
    Nat.mul_add]

/-- Selecting the same ranges in an arbitrary full table and decoding
them by local index is extensionally identical to the trace projection. -/
theorem packed_eq (g : Geom) (w : Source) (height : g.arena.logK = 22) :
    packed (cut g w) = view (readTrace g spendBook shape w) (cut g w) := by
  rw [← read_eq]
  have arena : (fun i : Word => if i.toNat < 2^21 then
      (cut g w .arena (2*i.toNat), cut g w .arena (1+2*i.toNat)) else (0,0)) = memory g w := by
    funext i
    rw [memory, height, flat_cell]
  unfold packed withWidths read
  dsimp only
  rw [arena]
  rw [Input.mk.injEq, Rows.mk.injEq, Pair.mk.injEq, Pair.mk.injEq, Pair.mk.injEq]
  exact ⟨indexed g w ⟨0,lg (stateEntryNumWords ordersAbi false),g.arena.esel,[]⟩ 0, rfl,
    ⟨packed_lane g w ordersRegion 0 0,
      ⟨packed_lane g w walkRegion 1 0, packed_lane g w walkRegion 1 1⟩,
      ⟨packed_lane g w spendRegion 1 0, packed_lane g w spendRegion 1 1⟩,
      ⟨packed_lane g w entrySrc 1 0, packed_lane g w entrySrc 1 1⟩⟩, rfl⟩

#assert_std_axioms packed_eq read_eq same_entry statement_length

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.ProofTable
