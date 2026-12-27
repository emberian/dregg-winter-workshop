import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.SemVmState
import Dsig.Piop.PointerLinkParts
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.SemVmLinks` — the links of a `sem_vm` trace, built from its compiled regions

`SemVmRefine.book_sound_ports` takes, as hypotheses, what each link of `sem_vm.rs` is meant to
certify (`hLook`, `hArena`, `hLookHash`, `AdjFact`, `StaticFact`, `TableFact`, `AlignedFact`). This
module builds every link the Rust runs as a function of a book's compiled regions and of a
committed trace, and derives those facts from the links holding (`Link.Ok`: every enabled port of
every lane holds the entry its pointer names). `SemVmLinkChecks` connects `Link.Ok` to the protocol
theorems of `Dsig.Piop.PointerLink` and `PortChecks`.

## The trace (`Trace`)

What the prover commits beside the statement: the lane tables of the active regions (`tabs`, in
region order; a region's segment), the entry's words, the arena (pair cells), the sponge table
(`2^spongeLg` instance records of 8 input and 4 output words), a companion table for every aligned
sponge port, and one pointer word for every lane and port of the three pointer links.

## The links

A `Link` is hosts (a lane table and the ports checked in each lane, `Host`), a record width `C`, an
entry table `entry : Nat → List Nat` and a pointer per host, port and lane. Its tuples are 64-bit
words as naturals (`portWords`: the port's value words, then its indexed coordinate).

| link | Rust (`sem_vm.rs`) | hosts | entry `j` |
|---|---|---|---|
| `execLink T W` | `exec_links` (`LinkKind::Exec(W)`) | every region's `lookupExecPorts` of `W` words | `entryAt` over the Rust placement of the regions whose record has `W` words: a lane's record, zeros in a gap, zeros everywhere when no region has such records (`empty_target_ports`) |
| `arenaLink T` | `build_link(LinkKind::Arena)`, `arena_target` | the entry's `entryArenaPorts`, every region's `arenaPorts` | `(fst, snd, j)` of cell `j` |
| `hashLink T` | `build_link(LinkKind::Hash)` | every region's `lookupHashPorts` | sponge record `j mod 2^spongeLg` |
| `adjLink t` | `adjacent_co`, `StaticTarget::Shift(1)`, `RecordSource::Host` | region `t`'s `adjPorts` | lane `j`'s record, zeros past the last lane; pointer `u ↦ u + 1` |
| `staticLink b tabs t (src, pos)` | `adjacent_co`'s groups by source and target | `t`'s static reads of region `src` at `pos`, and its row-0 calls of `src` | lane `j` of `src`'s table (zeros past it, or when `src` has no table); pointer `u ↦ pos.rowOf u` |
| `tableLink t tp` | `adjacent_co`, `RecordSource::Public` | the table read `tp` | `tableRec tp.tbl j`, zeros past the table |
| `AlignedOk T t p` | `aligned_co` | an aligned sponge port, every lane | the companion's entry `u`, column by column |

A table of the trace may have any number of lanes; its host has `2^⌈log2 n⌉` lanes, and past the
last lane a record is the zero tuple. `sem_vm.rs` only builds tables of `2^lv` lanes, every one of
them constrained by the region's circuit, where there is no such record. The hiding mode builds
the same links (`build_zk_link`).

## The root copy

The entry's root call is no port of a link. The wiring copies the entry's record words to the
record words of lane 0 of the statement's entry region (`Trace.RootCopy`, `sem_vm.rs`
`wire_root_call`), and the native execution lays the root's chain out first in that region's
table, so lane 0 is the root activation.

## What is proved

* `exec_gives_hLook`, `copy_gives_root`, `arena_gives_hArena` (the heap is `heapOf T.arena`, the
  committed arena read as a function), `arena_gives_entry`, `hash_gives_hLookHash` (the sponge is
  `T.spongeRel`: the rows of the committed sponge table and companions, and the words of the
  permutation ports), `adj_gives_AdjFact`, `static_gives_StaticFact`, `table_gives_TableFact`,
  `aligned_gives_AlignedFact`: each link's `Ok` (the root copy, for `copy_gives_root`) gives its
  fact. An enabled port's first word is its
  own `en` word, which is nonzero, so it cannot hold the zero record of a gap or of a lane past
  the table.
* `links_book_sound`, `links_entry_sound`: `book_sound_ports` and `entry_sound` with every link
  fact derived from `Trace.LinksOk`, and the root from `Trace.RootCopy`.
* `sponge_row_real`, `spongeRel_real`, `bookSem_mono`, `links_book_sound_real`: a sponge record
  that is the record of a witness of `keccakSponge64Circuit` is the one-block Keccak-p sponge of
  its 8 input words, so the semantics is the one over that function when the sponge coprocessors
  hold.
-/

namespace PanZk.Zkvm.SemVmLinks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.ExecLookup (Derives)
open Dsig.Piop.PointerLink (entryAt placeAlong rustOrder)

set_option autoImplicit false

/-! ## 1. Words, hosts, links -/

/-- `⌈log2 n⌉`: the lane variables of a table of `n` lanes (`next_power_of_two().trailing_zeros()`). -/
def lg (n : Nat) : Nat := Dsig.Piop.PointerLink.clog2 n

theorem le_two_pow_lg (n : Nat) : n ≤ 2 ^ lg n := Dsig.Piop.PointerLink.clog2_spec n

/-- The tuple a port holds in a lane: its value words, then its indexed coordinate (the arena's
cell), as naturals below `2^64`. -/
def portWords (p : Port) (w : Nat → BitVec 64) : List Nat :=
  (p.vals.map w).map BitVec.toNat ++ (match p.addr with | some a => [(w a).toNat] | none => [])

/-- The number of words of a port's tuple. -/
def portWidth (p : Port) : Nat := p.vals.length + (match p.addr with | some _ => 1 | none => 0)

theorem portWords_length (p : Port) (w : Nat → BitVec 64) : (portWords p w).length = portWidth p := by
  unfold portWords portWidth
  cases p.addr <;> simp

theorem portWords_lt (p : Port) (w : Nat → BitVec 64) : ∀ x ∈ portWords p w, x < 2 ^ 64 := by
  intro x hx
  unfold portWords at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact v.isLt
  · cases hp : p.addr with
    | none => rw [hp] at h; simp at h
    | some a => rw [hp] at h; simp at h; rw [h]; exact (w a).isLt

theorem portWords_none {p : Port} (h : p.addr = none) (w : Nat → BitVec 64) :
    portWords p w = (p.vals.map w).map BitVec.toNat := by
  unfold portWords; rw [h]; simp

theorem map_toNat_inj : ∀ {a b : List (BitVec 64)}, a.map BitVec.toNat = b.map BitVec.toNat → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- **An enabled port's tuple starts with a nonzero word** when its first value word is its `en`
word (every call, static read and table read). -/
theorem portWords_head {p : Port} {w : Nat → BitVec 64} (hh : p.vals.head? = some p.en)
    (hen : (w p.en).getLsbD 0 = true) : ∃ e, (portWords p w).head? = some e ∧ e ≠ 0 := by
  refine ⟨(w p.en).toNat, ?_, fun h0 => ?_⟩
  · unfold portWords
    cases hv : p.vals with
    | nil => rw [hv] at hh; simp at hh
    | cons a as => rw [hv] at hh; simp at hh; simp [hh]
  · have : w p.en = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    rw [this] at hen
    simp at hen

theorem replicate_head {C : Nat} {l : List Nat} {e : Nat} (h : List.replicate C 0 = l)
    (hh : l.head? = some e) : e = 0 := by
  subst h
  cases C with
  | zero => simp at hh
  | succ C => simp [List.replicate_succ] at hh; exact hh.symm

/-- A host of a link: a table of lanes, and the ports checked in every lane. -/
structure Host where
  lanes : List (Nat → BitVec 64)
  ports : List Port

/-- A host, unless it has no port (`link_hosts` keeps the regions with ports of the kind). -/
def hostOf (lanes : List (Nat → BitVec 64)) : List Port → Option Host
  | [] => none
  | p :: ps => some ⟨lanes, p :: ps⟩

theorem hostOf_mem {lanes : List (Nat → BitVec 64)} {ports : List Port} {p : Port} (hp : p ∈ ports) :
    hostOf lanes ports = some ⟨lanes, ports⟩ := by
  cases ports with
  | nil => simp at hp
  | cons _ _ => rfl

theorem hostOf_some {lanes : List (Nat → BitVec 64)} {ports : List Port} {H : Host}
    (h : hostOf lanes ports = some H) : H = ⟨lanes, ports⟩ := by
  cases ports with
  | nil => simp [hostOf] at h
  | cons _ _ => simp only [hostOf, Option.some.injEq] at h; exact h.symm

/-- A link: hosts, the record width, the entries, and the entry each port of each lane of each
host names (`ptr host port lane`: a committed pointer, or a fixed function of the lane). -/
structure Link where
  hosts : List Host
  C : Nat
  entry : Nat → List Nat
  ptr : Nat → Nat → Nat → Nat

/-- **A link holds**: every enabled port (bit 0 of its `en` word) of every lane of every host
holds the entry it names. -/
def Link.Ok (L : Link) : Prop :=
  ∀ (k : Nat) (hk : k < L.hosts.length) (p : Nat) (hp : p < L.hosts[k].ports.length)
    (u : Nat) (hu : u < L.hosts[k].lanes.length),
    (L.hosts[k].lanes[u] L.hosts[k].ports[p].en).getLsbD 0 = true →
      L.entry (L.ptr k p u) = portWords L.hosts[k].ports[p] L.hosts[k].lanes[u]

theorem Link.Ok.mem {L : Link} (h : L.Ok) {H : Host} (hH : H ∈ L.hosts) {p : Port} (hp : p ∈ H.ports)
    {w : Nat → BitVec 64} (hw : w ∈ H.lanes) (hen : (w p.en).getLsbD 0 = true) :
    ∃ j, L.entry j = portWords p w := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hH
  obtain ⟨pi, hpi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hw
  exact ⟨_, h k hk pi hpi u hu hen⟩

theorem Link.ok_of_no_hosts {L : Link} (h : L.hosts = []) : L.Ok := by
  intro k hk
  rw [h] at hk
  exact absurd hk (Nat.not_lt_zero _)

/-- A static link (`dsig_slab::adjacent_link`): one host, the entry a fixed function `σ` of the
port's own lane. -/
def Link.static (H : Host) (C : Nat) (σ : Nat → Nat) (entry : Nat → List Nat) : Link :=
  ⟨[H], C, entry, fun _ _ u => σ u⟩

theorem Link.static_ok {H : Host} {C : Nat} {σ : Nat → Nat} {entry : Nat → List Nat}
    (h : (Link.static H C σ entry).Ok) {p : Port} (hp : p ∈ H.ports) (u : Nat) (hu : u < H.lanes.length)
    (hen : (H.lanes[u] p.en).getLsbD 0 = true) : entry (σ u) = portWords p H.lanes[u] := by
  obtain ⟨pi, hpi, rfl⟩ := List.getElem_of_mem hp
  exact h 0 (Nat.zero_lt_one) pi hpi u hu hen

theorem Link.static_ok_of_no_ports {H : Host} {C : Nat} {σ : Nat → Nat} {entry : Nat → List Nat}
    (h : H.ports = []) : (Link.static H C σ entry).Ok := by
  intro k hk p hp
  have hk0 : k = 0 := by simp [Link.static] at hk; exact hk
  subst hk0
  have : p < H.ports.length := hp
  rw [h] at this
  exact absurd this (Nat.not_lt_zero _)

/-! ## 2. The trace -/

/-- What the prover commits for one proof of a book. -/
structure Trace where
  /-- The lane tables of the active regions, in region order. -/
  tabs : List (SemSrc × List (Nat → BitVec 64))
  /-- The entry's words (`entryCircuit`). -/
  entry : Nat → BitVec 64
  /-- The entry circuit's variant: its arena ports depend on it. -/
  rootMode : SemRootMode
  /-- The statement's entry region (`stmt.entry_region`): the region whose lane 0 the wiring
  copies the entry's record to. -/
  root : Nat
  obl : Bool
  /-- The arena: pair cell `j`. -/
  arena : List (BitVec 64 × BitVec 64)
  /-- The sponge table: `2^spongeLg` records, words `0..7` the inputs and `8..11` the outputs. -/
  spongeLg : Nat
  sponge : Nat → Nat → BitVec 64
  /-- The companion of an aligned sponge port of a region: one record for every lane. -/
  comp : SemSrc → Port → Nat → Nat → BitVec 64
  /-- The pointer words: of the exec link of each record width, by host, port and lane. -/
  execPtr : Nat → Nat → Nat → Nat → BitVec 64
  arenaPtr : Nat → Nat → Nat → BitVec 64
  hashPtr : Nat → Nat → Nat → BitVec 64

  /-- A state book extends the entry with public arguments and an output spine. -/
  stateAbi : Option SemVmState.StateAbi := none

def Trace.entryWords (T : Trace) : Nat :=
  match T.stateAbi with
  | none => (entryCircuit T.rootMode T.obl).numWords
  | some abi => SemVmState.stateEntryNumWords abi T.obl

def Trace.entryPorts (T : Trace) : List Port :=
  match T.stateAbi with
  | none => entryArenaPorts T.rootMode T.obl
  | some abi => SemVmState.stateEntryArenaPorts abi T.obl

theorem entry_pair (T : Trace) {p : Port} (hp : p ∈ T.entryPorts) :
    ∃ en a f s, p = ⟨en, some a, [f,s]⟩ := by
  unfold Trace.entryPorts at hp
  split at hp
  · cases hrm : T.rootMode <;> rw [hrm] at hp
    · cases hp
    · simp only [entryArenaPorts, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩
  · simp only [SemVmState.stateEntryArenaPorts, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> exact ⟨_, _, _, _, rfl⟩

theorem entry_width (T : Trace) {p : Port} (hp : p ∈ T.entryPorts) : portWidth p = 3 := by
  obtain ⟨_, _, _, _, rfl⟩ := entry_pair T hp
  rfl

/-- A lane's record as naturals. -/
def recWords (src : SemSrc) (w : Nat → BitVec 64) : List Nat := ((compile src).record.map w).map BitVec.toNat

/-- Record `u` of a region's table: the zero tuple of `C` words past its last lane. -/
def tabRec (C : Nat) (t : SemSrc × List (Nat → BitVec 64)) (u : Nat) : List Nat :=
  match t.2[u]? with
  | some w => recWords t.1 w
  | none => List.replicate C 0

/-- **An enabled exec port that holds a table's record `u` holds a lane's record.** -/
theorem tabRec_eq_port {C : Nat} {t : SemSrc × List (Nat → BitVec 64)} {u : Nat} {p : Port}
    {w : Nat → BitVec 64} (hadd : p.addr = none) (hh : p.vals.head? = some p.en)
    (hen : (w p.en).getLsbD 0 = true) (h : tabRec C t u = portWords p w) :
    ∃ hu : u < t.2.length, (compile t.1).record.map t.2[u] = p.vals.map w := by
  obtain ⟨e, he, hne⟩ := portWords_head hh hen
  unfold tabRec at h
  split at h
  · rename_i w' hw'
    obtain ⟨hu, rfl⟩ := List.getElem?_eq_some_iff.mp hw'
    rw [portWords_none hadd] at h
    exact ⟨hu, map_toNat_inj h⟩
  · exact absurd (replicate_head h he) hne

/-- An exec port (a call or a static read) has no indexed coordinate and starts with its `en`. -/
theorem exec_shape {r : CompiledSemRegion} {p : Port} (hp : p ∈ r.execPorts) :
    p.addr = none ∧ p.vals.head? = some p.en := by
  rcases mem_execPorts.mp hp with ⟨cp, _, rfl⟩ | ⟨lp, _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## 3. The exec link -/

/-- The regions whose record has `W` words: the parts of the exec link of width `W`
(`exec_parts`). -/
def execParts (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat) : List (SemSrc × List (Nat → BitVec 64)) :=
  tabs.filter fun t => (compile t.1).record.length = W

/-- The entry variables of the parts. -/
def execWs (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat) : List Nat :=
  (execParts tabs W).map fun t => lg t.2.length

/-- Record `u` of part `k`. -/
def execRec (tabs : List (SemSrc × List (Nat → BitVec 64))) (W k u : Nat) : List Nat :=
  match (execParts tabs W)[k]? with
  | some t => tabRec W t u
  | none => List.replicate W 0

/-- The exec link's entries: the parts at the Rust placement (`LinkTarget::placement`,
`Dsig.Piop.PointerLink.entryAt`), the zero record in a gap. -/
def execEntry (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat) : Nat → List Nat :=
  entryAt (execWs tabs W) (execRec tabs W) W (placeAlong (execWs tabs W) (rustOrder (execWs tabs W)) 0)

/-- The hosts of the exec link of width `W`: every region with lookup call ports of `W` words
(`link_hosts(LinkKind::Exec(W))`). -/
def execHosts (T : Trace) (W : Nat) : List Host :=
  (T.tabs.map fun t => (t.2, (compile t.1).lookupExecPorts)).filterMap
    fun lp => hostOf lp.1 (lp.2.filter fun p => p.vals.length = W)

/-- **The exec link of width `W`** (`exec_links`). -/
def execLink (T : Trace) (W : Nat) : Link :=
  ⟨execHosts T W, W, execEntry T.tabs W, fun k p u => (T.execPtr W k p u).toNat⟩

/-- **An exec entry with a nonzero first word is a lane's record**, never a gap or a lane past a
table (`ExecLookup.exec_port_reads_lane` for any width and for these tables). -/
theorem execEntry_reads (tabs : List (SemSrc × List (Nat → BitVec 64))) (W j : Nat) {l : List Nat} {e : Nat}
    (h : execEntry tabs W j = l) (hh : l.head? = some e) (he : e ≠ 0) :
    ∃ t ∈ tabs, ∃ u, tabRec W t u = l := by
  unfold execEntry entryAt at h
  split at h
  · unfold execRec at h
    split at h
    · rename_i t ht
      exact ⟨t, (List.mem_filter.mp (List.mem_of_getElem? ht)).1, _, h⟩
    · exact absurd (replicate_head h hh) he
  · exact absurd (replicate_head h hh) he

/-- **The exec links give `hLook`**: every enabled lookup call port holds a lane's record. -/
theorem exec_gives_hLook (T : Trace) (h : ∀ W, (execLink T W).Ok) :
    ∀ l ∈ tableLanes T.tabs, ∀ p ∈ (compile l.1).lookupExecPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ tableLanes T.tabs, p.vals.map l.2 = (compile m.1).record.map m.2 := by
  intro l hl p hp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  obtain ⟨hadd, hh⟩ := exec_shape ((execPorts_kinds _ p).mpr (Or.inl hp))
  have hpf : p ∈ (compile t.1).lookupExecPorts.filter fun p' => p'.vals.length = p.vals.length :=
    List.mem_filter.mpr ⟨hp, by simp⟩
  have hH : (⟨t.2, (compile t.1).lookupExecPorts.filter fun p' => p'.vals.length = p.vals.length⟩ : Host)
      ∈ (execLink T p.vals.length).hosts :=
    List.mem_filterMap.mpr ⟨(t.2, (compile t.1).lookupExecPorts), List.mem_map.mpr ⟨t, ht, rfl⟩, hostOf_mem hpf⟩
  obtain ⟨j, hj⟩ := (h p.vals.length).mem hH hpf (List.getElem_mem hi) hen
  obtain ⟨e, he, hne⟩ := portWords_head hh hen
  obtain ⟨t', ht', u, hu⟩ := execEntry_reads T.tabs _ j hj he hne
  obtain ⟨hu', hv⟩ := tabRec_eq_port hadd hh hen hu
  exact ⟨(t'.1, t'.2[u]), mem_tableLanes.mpr ⟨t', ht', u, hu', rfl⟩, hv.symm⟩

/-! ## 4. The arena link -/

/-- **The heap of a trace**: the committed arena read as a function of the cell, `(0, 0)` past it. -/
def heapOf (arena : List (BitVec 64 × BitVec 64)) : BitVec 64 → BitVec 64 × BitVec 64 :=
  fun a => arena.getD a.toNat (0#64, 0#64)

/-- The arena link's entry `j`: the pair of cell `j`, then `j` (an indexed target,
`arena_target`). A pointer here is a word; the Rust's has the arena's `w` bits, and below `2^w`
the entries are the same. -/
def arenaEntry (arena : List (BitVec 64 × BitVec 64)) (j : Nat) : List Nat :=
  [(heapOf arena (BitVec.ofNat 64 j)).1.toNat, (heapOf arena (BitVec.ofNat 64 j)).2.toNat,
    (BitVec.ofNat 64 j).toNat]

/-- The hosts of the arena link: the entry and every region with arena ports. -/
def arenaHosts (T : Trace) : List Host :=
  (([T.entry], T.entryPorts) :: T.tabs.map fun t => (t.2, (compile t.1).arenaPorts)).filterMap
    fun lp => hostOf lp.1 lp.2

/-- **The arena link** (`build_link(LinkKind::Arena)`). -/
def arenaLink (T : Trace) : Link :=
  ⟨arenaHosts T, 3, arenaEntry T.arena, fun k p u => (T.arenaPtr k p u).toNat⟩

/-- A pair port that holds an arena entry reads the heap at its cell. -/
theorem arena_port_reads (arena : List (BitVec 64 × BitVec 64)) (j en a f s : Nat) (w : Nat → BitVec 64)
    (h : arenaEntry arena j = portWords ⟨en, some a, [f, s]⟩ w) :
    [w f, w s] = [(heapOf arena (w a)).1, (heapOf arena (w a)).2] := by
  simp only [arenaEntry, portWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : BitVec.ofNat 64 j = w a := BitVec.eq_of_toNat_eq h3
  rw [ha] at h1 h2
  rw [← BitVec.eq_of_toNat_eq h1, ← BitVec.eq_of_toNat_eq h2]

/-- **The arena link gives `hArena`** for the heap `heapOf T.arena`. -/
theorem arena_gives_hArena (T : Trace) (h : (arenaLink T).Ok) :
    ∀ l ∈ tableLanes T.tabs, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heapOf T.arena (l.2 a)).1, (heapOf T.arena (l.2 a)).2] := by
  intro l hl p hp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  have hH : (⟨t.2, (compile t.1).arenaPorts⟩ : Host) ∈ (arenaLink T).hosts :=
    List.mem_filterMap.mpr ⟨(t.2, (compile t.1).arenaPorts),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), hostOf_mem hp⟩
  obtain ⟨j, hj⟩ := h.mem hH hp (List.getElem_mem hi) hen
  rcases mem_arenaPorts.mp hp with ⟨en, a, f, s, _, rfl⟩ | ⟨en, ptr, cells, c, _, _, rfl⟩
  · exact ⟨a, rfl, arena_port_reads _ j _ _ _ _ _ hj⟩
  · exact ⟨c.1, rfl, arena_port_reads _ j _ _ _ _ _ hj⟩

/-- **The arena link gives the entry's arena reads**: in `arenaHashPtr` mode the entry's enabled
arena ports read the heap (`entry_ports_sound` names their cells and words). -/
theorem arena_gives_entry (T : Trace) (h : (arenaLink T).Ok) :
    ∀ p ∈ T.entryPorts, (T.entry p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧
        p.vals.map T.entry = [(heapOf T.arena (T.entry a)).1, (heapOf T.arena (T.entry a)).2] := by
  intro p hp hen
  have hH : (⟨[T.entry], T.entryPorts⟩ : Host) ∈ (arenaLink T).hosts :=
    List.mem_filterMap.mpr ⟨([T.entry], T.entryPorts), List.mem_cons_self, hostOf_mem hp⟩
  obtain ⟨j, hj⟩ := h.mem hH hp (w := T.entry) List.mem_cons_self hen
  obtain ⟨_, _, _, _, rfl⟩ := entry_pair T hp
  exact ⟨_, rfl, arena_port_reads _ j _ _ _ _ _ hj⟩

/-! ## 5. The hash link and the sponge of a trace -/

/-- Record `j` of the sponge table: 8 input words, then 4 output words. -/
def spongeRec (T : Trace) (j : Nat) : List (BitVec 64) := (List.range 12).map (T.sponge j)

/-- Entry `i` of the companion of an aligned sponge port: one column for each value word. -/
def compRec (T : Trace) (src : SemSrc) (p : Port) (i : Nat) : List (BitVec 64) :=
  (List.range p.vals.length).map (T.comp src p i)

/-- **The sponge of a trace**: the instances its tables hold. A record of the sponge table, an
entry of a companion, or the words of a permutation port of a lane (`KeccakInPlaceCo` has no table:
the instances are the hosts' words). `spongeRel_real` says when these are the Keccak-p sponge. -/
def Trace.spongeRel (T : Trace) (io : List (BitVec 64)) : Prop :=
  (∃ j, j < 2 ^ T.spongeLg ∧ io = spongeRec T j) ∨
  (∃ t ∈ T.tabs, ∃ p ∈ (compile t.1).alignedPorts, ¬ isPerm p ∧ ∃ i, i < t.2.length ∧ io = compRec T t.1 p i) ∨
  (∃ t ∈ T.tabs, ∃ p ∈ (compile t.1).alignedPorts, isPerm p ∧ ∃ w ∈ t.2, io = p.vals.map w)

/-- The hash link's entry `j`: the sponge record its `spongeLg` pointer bits name. `sem_vm.rs`
keeps a sponge table of at least two instances (`spongeLg ≥ 1`), so its entry space is the table
and has no gap: the sponge record has no column that an enabled port keeps nonzero. -/
def hashEntry (T : Trace) (j : Nat) : List Nat := (spongeRec T (j % 2 ^ T.spongeLg)).map BitVec.toNat

/-- The hosts of the hash link: every region with lookup hash ports. -/
def hashHosts (T : Trace) : List Host :=
  (T.tabs.map fun t => (t.2, (compile t.1).lookupHashPorts)).filterMap fun lp => hostOf lp.1 lp.2

/-- **The hash link** (`build_link(LinkKind::Hash)`). -/
def hashLink (T : Trace) : Link :=
  ⟨hashHosts T, 12, hashEntry T, fun k p u => (T.hashPtr k p u).toNat⟩

theorem mem_lookupHashPorts {r : CompiledSemRegion} {p : Port} (hp : p ∈ r.lookupHashPorts) :
    ∃ en ins outs, Effect.hash en ins outs ∈ r.effects ∧ p = ⟨en, none, ins ++ outs⟩ := by
  simp only [CompiledSemRegion.lookupHashPorts, List.mem_flatMap] at hp
  obtain ⟨e, he, hp⟩ := hp
  cases e with
  | hash en ins outs => simp [Effect.lookupHashPorts] at hp; exact ⟨en, ins, outs, he, hp⟩
  | _ => simp [Effect.lookupHashPorts] at hp

/-- **The hash link gives `hLookHash`** for the sponge `T.spongeRel`. -/
theorem hash_gives_hLookHash (T : Trace) (h : (hashLink T).Ok) :
    ∀ l ∈ tableLanes T.tabs, ∀ p ∈ (compile l.1).lookupHashPorts, (l.2 p.en).getLsbD 0 = true →
      T.spongeRel (p.vals.map l.2) := by
  intro l hl p hp hen
  obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
  have hH : (⟨t.2, (compile t.1).lookupHashPorts⟩ : Host) ∈ (hashLink T).hosts :=
    List.mem_filterMap.mpr ⟨(t.2, (compile t.1).lookupHashPorts), List.mem_map.mpr ⟨t, ht, rfl⟩, hostOf_mem hp⟩
  obtain ⟨j, hj⟩ := h.mem hH hp (List.getElem_mem hi) hen
  obtain ⟨en, ins, outs, _, rfl⟩ := mem_lookupHashPorts hp
  rw [portWords_none rfl] at hj
  exact Or.inl ⟨j % 2 ^ T.spongeLg, Nat.mod_lt _ (Nat.two_pow_pos _), (map_toNat_inj hj).symm⟩

/-! ## 6. The adjacent link -/

/-- **The adjacent link of a region's table** (`adjacent_co`, `StaticTarget::Shift(1)`): an enabled
adjacent port of lane `u` holds lane `u + 1`'s record. -/
def adjLink (t : SemSrc × List (Nat → BitVec 64)) : Link :=
  Link.static ⟨t.2, (compile t.1).adjPorts⟩ (compile t.1).record.length (· + 1)
    (tabRec (compile t.1).record.length t)

/-- **The adjacent links give `AdjFact`.** -/
theorem adj_gives_AdjFact (tabs : List (SemSrc × List (Nat → BitVec 64))) (h : ∀ t ∈ tabs, (adjLink t).Ok) :
    AdjFact tabs := by
  intro t ht i hi p hp hen
  obtain ⟨hadd, hh⟩ := exec_shape ((execPorts_kinds _ p).mpr (Or.inr (Or.inl hp)))
  have := Link.static_ok (h t ht) (H := ⟨t.2, (compile t.1).adjPorts⟩) hp i hi hen
  obtain ⟨hj, hv⟩ := tabRec_eq_port hadd hh hen this
  exact ⟨hj, hv.symm⟩

/-! ## 7. The static links -/

/-- The static port of an effect with its group: a static read of region `src` at `pos`, or a
row-0 anchored call of region `target` (`StaticTarget::Row(0)`). -/
def staticPortOf : Effect → Option ((Nat × StaticAt) × Port)
  | .look lp => some ((lp.src, lp.pos), ⟨lp.en, none, lp.portVals⟩)
  | .call cp => if cp.adj then none else cp.row0.map fun target => ((target, StaticAt.row 0), ⟨cp.en, none, cp.vals⟩)
  | _ => none

/-- The ports of one group of a region (`adjacent_co` groups by source region and target row). -/
def staticGroup (r : CompiledSemRegion) (key : Nat × StaticAt) : List Port :=
  r.effects.filterMap fun e => (staticPortOf e).bind fun kp => if kp.1 = key then some kp.2 else none

/-- The table of region `id`, if it is active. -/
def srcTab (tabs : List (SemSrc × List (Nat → BitVec 64))) (id : Nat) : Option (SemSrc × List (Nat → BitVec 64)) :=
  tabs.find? fun t => t.1.regionId == id

/-- The record width of the book's region `id`. -/
def bookWidth (b : SemBook) (id : Nat) : Nat :=
  match b.srcs.find? (fun s => s.regionId == id) with
  | some s => (compile s).record.length
  | none => 0

/-- A static link's entry `j`: lane `j`'s record in the source's table, the zero record past it
or when the source has no table (the empty public table of `adjacent_co`). -/
def staticEntry (tabs : List (SemSrc × List (Nat → BitVec 64))) (C id j : Nat) : List Nat :=
  match srcTab tabs id with
  | some t' => tabRec C t' j
  | none => List.replicate C 0

/-- **A static link of a region's table**: its group `(src, pos)` against region `src`'s table. -/
def staticLink (b : SemBook) (tabs : List (SemSrc × List (Nat → BitVec 64))) (t : SemSrc × List (Nat → BitVec 64))
    (key : Nat × StaticAt) : Link :=
  Link.static ⟨t.2, staticGroup (compile t.1) key⟩ (bookWidth b key.1) key.2.rowOf
    (staticEntry tabs (bookWidth b key.1) key.1)

theorem staticEntry_eq_port {tabs : List (SemSrc × List (Nat → BitVec 64))} {C id j : Nat} {p : Port}
    {w : Nat → BitVec 64} (hadd : p.addr = none) (hh : p.vals.head? = some p.en)
    (hen : (w p.en).getLsbD 0 = true) (h : staticEntry tabs C id j = portWords p w) :
    ∃ t' ∈ tabs, t'.1.regionId = id ∧ ∃ hj : j < t'.2.length, p.vals.map w = (compile t'.1).record.map t'.2[j] := by
  unfold staticEntry at h
  split at h
  · rename_i t' hfind
    unfold srcTab at hfind
    obtain ⟨hj, hv⟩ := tabRec_eq_port hadd hh hen h
    have hb := List.find?_some hfind
    exact ⟨t', List.mem_of_find?_eq_some hfind, eq_of_beq hb, hj, hv.symm⟩
  · obtain ⟨e, he, hne⟩ := portWords_head hh hen
    exact absurd (replicate_head h he) hne

/-- Recover a static read at its shifted or fixed row. An enabled port
cannot match the padded zero entry. -/
theorem staticLink_look {b : SemBook} {tabs : List (SemSrc × List (Nat → BitVec 64))}
    {t : SemSrc × List (Nat → BitVec 64)} {lp : LookPort}
    (hlp : Effect.look lp ∈ (compile t.1).effects)
    (h : (staticLink b tabs t (lp.src, lp.pos)).Ok) (i : Nat) (hi : i < t.2.length) :
    LookOk tabs t.2[i] i lp := by
  intro hen
  have hmem : (⟨lp.en, none, lp.portVals⟩ : Port) ∈ staticGroup (compile t.1) (lp.src, lp.pos) :=
    List.mem_filterMap.mpr ⟨_, hlp, by simp [staticPortOf]⟩
  exact staticEntry_eq_port (p := ⟨lp.en, none, lp.portVals⟩) rfl rfl hen
    (Link.static_ok h (H := ⟨t.2, staticGroup (compile t.1) (lp.src, lp.pos)⟩) hmem i hi hen)

/-- A non-adjacent call with an anchor uses the callee's row zero,
regardless of which row the caller occupies. -/
theorem staticLink_callRow0 {b : SemBook} {tabs : List (SemSrc × List (Nat → BitVec 64))}
    {t : SemSrc × List (Nat → BitVec 64)} {cp : CallPort} {target : Nat}
    (hcp : Effect.call cp ∈ (compile t.1).effects) (ha : cp.adj = false) (hr : cp.row0 = some target)
    (h : (staticLink b tabs t (target, StaticAt.row 0)).Ok) (i : Nat) (hi : i < t.2.length) :
    CallRow0Ok tabs t.2[i] (cp, target) := by
  intro hen
  have hmem : (⟨cp.en, none, cp.vals⟩ : Port) ∈ staticGroup (compile t.1) (target, StaticAt.row 0) :=
    List.mem_filterMap.mpr ⟨_, hcp, by simp [staticPortOf, ha, hr]⟩
  exact staticEntry_eq_port (p := ⟨cp.en, none, cp.vals⟩) rfl rfl hen
    (Link.static_ok h (H := ⟨t.2, staticGroup (compile t.1) (target, StaticAt.row 0)⟩) hmem i hi hen)

/-- **The static links give `StaticFact`.** -/
theorem static_gives_StaticFact (b : SemBook) (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (h : ∀ t ∈ tabs, ∀ key, (staticLink b tabs t key).Ok) : StaticFact tabs :=
  ⟨fun t ht i hi lp hlp => staticLink_look hlp (h t ht _) i hi,
   fun t ht i hi cp target hcp ha hr => staticLink_callRow0 hcp ha hr (h t ht _) i hi⟩

/-! ## 8. The public-table links -/

/-- A table link's entry `j`: the record of row `j` (`tableRec`), the zero record past the table. -/
def tableEntry (tp : TablePort) (j : Nat) : List Nat :=
  if j < tp.tbl.length then (tableRec tp.tbl j).map BitVec.toNat else List.replicate (2 + tp.vals.length) 0

/-- **The link of one table read** (`adjacent_co`, `RecordSource::Public`). -/
def tableLink (t : SemSrc × List (Nat → BitVec 64)) (tp : TablePort) : Link :=
  Link.static ⟨t.2, [⟨tp.en, none, tp.portVals⟩]⟩ (2 + tp.vals.length) tp.pos.rowOf (tableEntry tp)

/-- **The table links give `TableFact`.** -/
theorem table_gives_TableFact (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (h : ∀ t ∈ tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → (tableLink t tp).Ok) : TableFact tabs := by
  intro t ht i hi tp htp hen
  have := Link.static_ok (h t ht tp htp) (H := ⟨t.2, [⟨tp.en, none, tp.portVals⟩]⟩)
    (p := ⟨tp.en, none, tp.portVals⟩) List.mem_cons_self i hi hen
  unfold tableEntry at this
  split at this
  · rename_i hj
    rw [portWords_none rfl] at this
    exact ⟨hj, (map_toNat_inj this).symm⟩
  · obtain ⟨e, he, hne⟩ := portWords_head (p := ⟨tp.en, none, tp.portVals⟩) (w := t.2[i]) rfl hen
    exact absurd (replicate_head this he) hne

/-! ## 9. The aligned link -/

/-- **An aligned sponge port holds its companion**: in every lane, every value word is the
companion's column of that lane's entry (`aligned_co`; there is no enable). -/
def AlignedOk (T : Trace) (t : SemSrc × List (Nat → BitVec 64)) (p : Port) : Prop :=
  ∀ c, c < p.vals.length → ∀ (i : Nat) (hi : i < t.2.length), t.2[i] (p.vals.getD c 0) = T.comp t.1 p i c

/-- **The aligned links give `AlignedFact`** for the sponge `T.spongeRel` and the companions
`compRec T`. A permutation port's words and a companion's entries are instances of `T.spongeRel`
by its definition; the link gives that a sponge port's words are its companion's entry. -/
theorem aligned_gives_AlignedFact (T : Trace)
    (h : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → AlignedOk T t p) :
    AlignedFact T.spongeRel T.tabs (compRec T) := by
  refine ⟨fun t ht i hi p hp hperm => ?_, fun t ht p hp hperm i hi => ?_, fun t ht i hi p hp hperm => ?_⟩
  · exact Or.inr (Or.inr ⟨t, ht, p, hp, hperm, t.2[i], List.getElem_mem hi, rfl⟩)
  · exact Or.inr (Or.inl ⟨t, ht, p, hp, hperm, i, hi, rfl⟩)
  · unfold compRec
    apply List.ext_getElem (by simp)
    intro c h1 h2
    have hc : c < p.vals.length := by simpa using h1
    have := h t ht p hp hperm c hc i hi
    simp only [List.getElem_map, List.getElem_range]
    rw [← this]
    congr 1
    simp [List.getD_eq_getElem?_getD, hc]

/-! ## 10. The root copy -/

/-- **The root copy** (`sem_vm.rs` `wire_root_call`, in the wiring of both modes): the entry's
record words `rec` hold the record words of lane 0 of the entry region's table, word for word. The
wiring's word copies are the pairs `(rec[i], record[i])`; the receiver refuses the statement when
the entry region has no table or its record has another width than `rec`, so the copy is
`False` there. -/
def Trace.RootCopy (T : Trace) (rec : List Nat) : Prop :=
  match srcTab T.tabs T.root with
  | some (src, w :: _) => rec.map T.entry = (compile src).record.map w
  | _ => False

instance (T : Trace) (rec : List Nat) : Decidable (T.RootCopy rec) := by
  unfold Trace.RootCopy; split <;> infer_instance

/-- **The root copy gives the root**: the entry's record is the record of a lane of the trace
(`entry_sound`'s `hRoot`), lane 0 of the entry region's table. -/
theorem copy_gives_root (T : Trace) (rec : List Nat) (h : T.RootCopy rec) :
    ∃ m ∈ tableLanes T.tabs, rec.map T.entry = (compile m.1).record.map m.2 := by
  unfold Trace.RootCopy at h
  split at h
  · rename_i src w ws hfind
    refine ⟨(src, w), mem_tableLanes.mpr ⟨(src, w :: ws), List.mem_of_find?_eq_some hfind, 0,
      Nat.zero_lt_succ _, rfl⟩, h⟩
  · exact h.elim

/-! ## 11. Every link at once -/

/-- **Every link of a trace holds.** -/
structure Trace.LinksOk (T : Trace) (b : SemBook) : Prop where
  exec : ∀ W, (execLink T W).Ok
  arena : (arenaLink T).Ok
  hash : (hashLink T).Ok
  adj : ∀ t ∈ T.tabs, (adjLink t).Ok
  static : ∀ t ∈ T.tabs, ∀ key, (staticLink b T.tabs t key).Ok
  table : ∀ t ∈ T.tabs, ∀ tp, Effect.tread tp ∈ (compile t.1).effects → (tableLink t tp).Ok
  aligned : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → AlignedOk T t p

/-- **`book_sound_ports` with every link fact derived.** If the lanes of a trace satisfy their
regions' circuits and field systems and every link of the trace holds, every enabled lane's record
is in the book's semantics over the heap `heapOf T.arena` and the sponge `T.spongeRel`.

Hypotheses and who discharges them: `hcost` is a property of the book (`allSemBooks_costs` for the
pinned ones); `hSat` is what the region coprocessors prove of the committed lanes
(`RaggedSimdWordAndCo`, and `SimdBinExtMulCo` for `FieldSat`); `hOk` is discharged up to the
protocol's error by `SemVmLinkChecks.trace_sound`. -/
theorem links_book_sound (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hOk : T.LinksOk b) :
    ∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2)) :=
  book_sound_ports b hcost (heapOf T.arena) T.spongeRel T.tabs (compRec T) hSat
    (exec_gives_hLook T hOk.exec) (adj_gives_AdjFact T.tabs hOk.adj) (static_gives_StaticFact b T.tabs hOk.static)
    (arena_gives_hArena T hOk.arena) (hash_gives_hLookHash T hOk.hash) (aligned_gives_AlignedFact T hOk.aligned)
    (table_gives_TableFact T.tabs hOk.table)

/-- **`entry_sound` with every link fact derived.** With the entry's `en` word `!0` (the statement
pins it, `pin_entry_statement`) and the root copy, the entry's record is in the book's semantics.
Who discharges `hwe` and `hcopy`: the wiring coprocessor, which holds the entry's words to the
statement and copies its record to lane 0 of the entry region. The other hypotheses are
`links_book_sound`'s. -/
theorem links_entry_sound (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hOk : T.LinksOk b) (hwe : T.entry entryWEn = BitVec.allOnes 64) (hcopy : T.RootCopy entryRecord) :
    BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)) := by
  obtain ⟨m, hm, hv⟩ := copy_gives_root T entryRecord hcopy
  have h0 := congrArg (fun l => l.head?) hv
  simp [entryRecord, CompiledSemRegion.record, hwe] at h0
  rw [hv]
  exact links_book_sound b hcost T hSat hOk m hm h0.symm

/-! ## 12. The sponge of a trace is the Keccak-p sponge -/

/-- The instance record of a witness of `keccakSponge64Circuit rounds dom`: its 8 input words,
then the first 4 words of its last state. -/
def spongeRecOf (rounds : Nat) (v : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 8).map v ++ (List.range 4).map fun j => v (25 * rounds + j)

/-- **A one-block sponge instance**: 12 words whose last 4 are the first words of
`Keccak-p[1600, rounds]` of the first 8 padded with the domain byte `dom` (Keccak-256 is
`rounds = 24`, `dom = 0x01`; TurboSHAKE12 is `rounds = 12`, `dom = 0x1F`). -/
def SpongeReal (rounds : Nat) (dom : UInt8) (io : List (BitVec 64)) : Prop :=
  io.length = 12 ∧ ∀ j, j < 4 →
    io.getD (8 + j) 0#64 = keccakPRounds rounds rounds (sponge64InitState dom fun i => io.getD i 0#64) j

/-- **A permutation instance**: 50 words whose last 25 are `Keccak-p[1600, rounds]` of the first 25. -/
def PermReal (rounds : Nat) (io : List (BitVec 64)) : Prop :=
  io.length = 50 ∧ ∀ i, i < 25 →
    io.getD (25 + i) 0#64 = keccakPRounds rounds rounds (fun j => if j < 25 then io.getD j 0#64 else 0#64) i

/-- **An instance's width names its kind.** An instance of the relation `trace_sound_real` exports
that is not 50 words long is a one-block sponge instance. -/
theorem spongeReal_of_length {rounds : Nat} {dom : UInt8} {io : List (BitVec 64)}
    (h : SpongeReal rounds dom io ∨ PermReal rounds io) (hl : io.length ≠ 50) : SpongeReal rounds dom io :=
  h.resolve_right fun hp => hl hp.1

/-- An instance of the relation `trace_sound_real` exports that is not 12 words long is a
permutation instance. -/
theorem permReal_of_length {rounds : Nat} {dom : UInt8} {io : List (BitVec 64)}
    (h : SpongeReal rounds dom io ∨ PermReal rounds io) (hl : io.length ≠ 12) : PermReal rounds io :=
  h.resolve_left fun hs => hl hs.1

/-- The four output words of the one-block sponge on the eight words `inp`. -/
def spongeOutOf (rounds : Nat) (dom : UInt8) (inp : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 4).map fun j => keccakPRounds rounds rounds (sponge64InitState dom fun i => inp.getD i 0#64) j

/-- **A one-block sponge instance on eight input words is its function's value**: the words after
the inputs are `spongeOutOf` of them. -/
theorem spongeReal_append {rounds : Nat} {dom : UInt8} {inp out : List (BitVec 64)} (hinp : inp.length = 8)
    (h : SpongeReal rounds dom (inp ++ out)) : out = spongeOutOf rounds dom inp := by
  obtain ⟨hl, hv⟩ := h
  have hout : out.length = 4 := by rw [List.length_append, hinp] at hl; omega
  have hinit : sponge64InitState dom (fun i => (inp ++ out).getD i 0#64) =
      sponge64InitState dom (fun i => inp.getD i 0#64) := by
    funext j
    unfold sponge64InitState
    split
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rfl
  apply List.ext_getElem (by simp [spongeOutOf, hout])
  intro j h1 _
  have := hv j (by omega)
  rw [hinit] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show inp.length ≤ 8 + j by omega),
    hinp, show 8 + j - 8 = j by omega, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp [spongeOutOf, this]

/-- **A one-block hash query of the exported semantics is answered by the sponge.** Over the
relation `trace_sound_real` exports, a reply that `ReplyOk` allows to a hash query on eight input
words with four outputs (`SOp.hash`, `SP.hash64`) is `spongeOutOf` of the inputs: the query fixes
the reply's width, and 12 words are not a permutation instance's 50. -/
theorem replyOk_hash_real {heap : BitVec 64 → BitVec 64 × BitVec 64} {rounds : Nat} {dom : UInt8}
    {ins r : List (BitVec 64)} (hin : ins.length = 8)
    (h : ReplyOk heap (fun io => SpongeReal rounds dom io ∨ PermReal rounds io) (.hash ins 4, r)) :
    SpongeReal rounds dom (ins ++ r) ∧ r = spongeOutOf rounds dom ins := by
  obtain ⟨hl, hsp⟩ := h
  have hs := spongeReal_of_length hsp (by rw [List.length_append, hin, hl]; decide)
  exact ⟨hs, spongeReal_append hin hs⟩

/-- **A permutation query of the exported semantics is answered by the permutation.** Over the
relation `trace_sound_real` exports, a reply that `ReplyOk` allows to a hash query on 25 input
words with 25 outputs (`SP.perm`) makes a permutation instance. -/
theorem replyOk_perm_real {heap : BitVec 64 → BitVec 64 × BitVec 64} {rounds : Nat} {dom : UInt8}
    {ins r : List (BitVec 64)} (hin : ins.length = 25)
    (h : ReplyOk heap (fun io => SpongeReal rounds dom io ∨ PermReal rounds io) (.hash ins 25, r)) :
    PermReal rounds (ins ++ r) := by
  obtain ⟨hl, hsp⟩ := h
  exact permReal_of_length hsp (by rw [List.length_append, hin, hl]; decide)

/-- **A sponge record of a satisfying witness is the sponge of its inputs**
(`keccakSponge64_sound`). -/
theorem sponge_row_real (rounds : Nat) (dom : UInt8) (v : Nat → BitVec 64)
    (hsat : (keccakSponge64Circuit rounds dom).Sat v) : SpongeReal rounds dom (spongeRecOf rounds v) := by
  obtain ⟨_, hout⟩ := keccakSponge64_sound rounds dom v hsat
  have hin : ∀ i, i < 8 → (spongeRecOf rounds v).getD i 0#64 = v i := by
    intro i hi
    simp [spongeRecOf, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
  have hst : sponge64InitState dom (fun i => (spongeRecOf rounds v).getD i 0#64) = sponge64InitState dom v := by
    funext j
    unfold sponge64InitState
    split
    · exact hin j ‹_›
    · rfl
  refine ⟨by simp [spongeRecOf], fun j hj => ?_⟩
  rw [hst, ← hout j (by omega)]
  simp [spongeRecOf, List.getD_eq_getElem?_getD, List.getElem?_append_right, hj]

/-- **The sponge of a trace is the real one** when its tables' records are records of satisfying
witnesses and its permutation ports hold permutations.

Who discharges the hypotheses: `hTab` the sponge's rows of the `"keccak"` segment (`sem_vm.rs`
`sponge_co`: `KeccakSponge1BlockCo`; in the hiding mode the tiled `keccakSponge64Circuit`, a region
of the regions batch); `hComp` the same on each companion segment (`companion_co`; hiding: one
region of the regions batch per companion); `hPerm` the Keccak-GKR on the regions' own words
(`perm_co`, `KeccakInPlaceCo`). None of the three is derived here from an accepting verifier. -/
theorem spongeRel_real (T : Trace) (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal rounds (p.vals.map w)) :
    ∀ io, T.spongeRel io → SpongeReal rounds dom io ∨ PermReal rounds io := by
  rintro io (⟨j, hj, rfl⟩ | ⟨t, ht, p, hp, hperm, i, hi, rfl⟩ | ⟨t, ht, p, hp, hperm, w, hw, rfl⟩)
  · obtain ⟨v, hv, he⟩ := hTab j hj
    rw [he]
    exact Or.inl (sponge_row_real rounds dom v hv)
  · obtain ⟨v, hv, he⟩ := hComp t ht p hp hperm i hi
    rw [he]
    exact Or.inl (sponge_row_real rounds dom v hv)
  · exact Or.inr (hPerm t ht p hp hperm w hw)

theorem replyOk_mono {heap : BitVec 64 → BitVec 64 × BitVec 64} {sp sp' : List (BitVec 64) → Prop}
    (h : ∀ io, sp io → sp' io) (q : Query × Reply) (hq : ReplyOk heap sp q) : ReplyOk heap sp' q := by
  obtain ⟨q, r⟩ := q
  cases q <;> first | exact ⟨hq.1, h _ hq.2⟩ | exact hq

/-- **The book's semantics grows with the sponge**: a record that derives over a sponge derives
over any sponge that allows at least its instances. -/
theorem bookSem_mono (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) {sp sp' : List (BitVec 64) → Prop}
    (h : ∀ io, sp io → sp' io) (r : SRec) (hr : BookSem b heap sp r) : BookSem b heap sp' r := by
  unfold BookSem at hr ⊢
  induction hr with
  | mk r calls hrun _ ih =>
    obtain ⟨src, hsrc, hreg, hc, rs, h1, h2, h3, h4, h5⟩ := hrun
    exact Derives.mk r calls ⟨src, hsrc, hreg, hc, rs, h1, h2, h3, h4, fun q hq => replyOk_mono h q (h5 q hq)⟩ ih

/-- **`links_book_sound` and `links_entry_sound` over the Keccak-p sponge.** Every enabled lane's
record, and the entry's when its `en` is `!0` and the root copy holds, is in the book's semantics over the committed heap
and the relation "a one-block sponge instance or a permutation instance".

Hypotheses: `links_book_sound`'s, and `spongeRel_real`'s three (the sponge coprocessors). -/
theorem links_book_sound_real (b : SemBook) (hcost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hOk : T.LinksOk b) (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2,
      PermReal rounds (p.vals.map w)) :
    (∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
      BookSem b (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
        (recOfVals ((compile l.1).record.map l.2))) ∧
    (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
      BookSem b (heapOf T.arena) (fun io => SpongeReal rounds dom io ∨ PermReal rounds io)
        (recOfVals (entryRecord.map T.entry))) :=
  ⟨fun l hl hen => bookSem_mono b _ (spongeRel_real T rounds dom hTab hComp hPerm) _
      (links_book_sound b hcost T hSat hOk l hl hen),
   fun hwe hcopy => bookSem_mono b _ (spongeRel_real T rounds dom hTab hComp hPerm) _
      (links_entry_sound b hcost T hSat hOk hwe hcopy)⟩

#assert_std_axioms entry_pair entry_width exec_gives_hLook copy_gives_root arena_gives_hArena arena_gives_entry hash_gives_hLookHash
  adj_gives_AdjFact static_gives_StaticFact table_gives_TableFact aligned_gives_AlignedFact links_book_sound
  links_entry_sound sponge_row_real spongeRel_real bookSem_mono links_book_sound_real spongeReal_of_length
  permReal_of_length spongeReal_append replyOk_hash_real replyOk_perm_real

end PanZk.Zkvm.SemVmLinks
