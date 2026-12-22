-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmLaneWords

/-! # `PanZk.Zkvm.SemVmHiddenBookSound` — a hiding `sem_vm` proof of a book, from its committed table

`SemVmHiddenPlacement` says when a committed table holds a trace. Here the trace is read off the
table, whatever the prover committed, so nothing about the table is assumed.

* `readTrace G b sh W`: the lanes, the entry, the arena, the sponge's records and the companions are
  the words of `W` at the segments of `G`; a pointer is the entry its word's one-hot chunks name
  (`nameOf`), if they name one. `placed_read`: every table of 64-bit words holds the trace read off it.
* `BookOk b`: what a book must satisfy: costs, ports and records inside the lanes, link widths,
  distinct region ids, broadcast reads of row 0. `bookOk_of_ops` reads it off the operation lists
  (`bookTidy`), so no region is compiled.
* `ShapeOk G T`: what `PointerLinkCo::new` checks of a trace's shape (pointers of at most 32 bits, an
  arena with a pair cell, a sponge table of at least two instances with twelve columns).
* `BookRuns`: the proof has the run of each link coprocessor `sem_vm.rs` builds for the trace, on the
  canonical layouts `execLay`, `arenaLay`, `hashLay`, `adjLay`, `alignedLay`.
* `linkBound`: the largest numerator of those runs' bounds.
* `placed_trace_sound`, `book_hidden_trace_sound`: the trace is in the book's semantics, or the hiding
  verifier accepts on at most `(linkBound + 1) / |S|` of the coins. What is left to the other
  coprocessors is `hSat`: each lane read off the table satisfies its region's circuit and field rows.
* `tooth_unbacked_call`: a call at a width with no active target breaks the exec link, and it is the
  adjacent link's empty-table host that refuses it.

`SemVmHiddenBooks` has the sBPF call book and the SolanaSquared step book.
-/

namespace PanZk.Zkvm.HiddenBookSound

set_option autoImplicit false

open Dsig.Crypto.HiddenRun
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (entryVarsOf)
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenPointer (PLay PHost PtrRun pointerProg hostWord tgtWord)
open PanZk.Zkvm.HiddenAligned (AHost APort ALink alignedProg)
open PanZk.Zkvm.HiddenAdjacent (AdjHost AdjGroup AdjLink adjProg laneCost srcCost wts laneWord)
open PanZk.Zkvm.HiddenLayoutWf PanZk.Zkvm.HiddenLinkRuns PanZk.Zkvm.HiddenPlacement
open PanZk.Zkvm.LaneWords (rowsZero rowZ tidyOp tidySrc tidySrc_sound region_fits)

/-! ## 1. The pointer a word names -/

/-- Numbers with the same digits are equal. -/
theorem digits_ext : ∀ (ws : List Nat) (a c : Nat), a < 2 ^ ws.sum → c < 2 ^ ws.sum →
    (∀ i, i < ws.length → a / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0 = c / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0) → a = c
  | [], a, c, ha, hc, _ => by simp at ha hc; omega
  | w :: ws, a, c, ha, hc, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one, List.getD_cons_zero] at h0
    rw [List.sum_cons, Nat.pow_add] at ha hc
    have hq : a / 2 ^ w = c / 2 ^ w := digits_ext ws _ _ (Nat.div_lt_of_lt_mul ha) (Nat.div_lt_of_lt_mul hc) fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ, Nat.pow_add, ← Nat.div_div_eq_div_mul] using this
    rw [← Nat.div_add_mod a (2 ^ w), ← Nat.div_add_mod c (2 ^ w), hq, h0]

/-- The word `x` reads as the entry `σ`: each chunk's bits are the one-hot vector of `σ`'s digit. -/
def ReadsAs (L : PLay) (x σ : Nat) : Prop :=
  σ < 2 ^ L.w ∧ ∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i → x.testBit (L.off i + v) = decide (v = σ / 2 ^ L.sh i % 2 ^ L.wd i)

/-- **A pointer word names at most one entry.** -/
theorem readsAs_unique {L : PLay} {x a c : Nat} (ha : ReadsAs L x a) (hc : ReadsAs L x c) : a = c :=
  digits_ext L.ws a c ha.1 hc.1 fun i hi => by
    have hlt : a / 2 ^ L.sh i % 2 ^ L.wd i < 2 ^ L.wd i := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h1 := ha.2 i hi _ hlt
    rw [hc.2 i hi _ hlt, decide_eq_true (rfl : a / 2 ^ L.sh i % 2 ^ L.wd i = _)] at h1
    exact of_decide_eq_true h1

open Classical in
/-- The entry a pointer word names, `0` when it names none. -/
noncomputable def nameOf (L : PLay) (x : Nat) : BitVec 64 :=
  if h : ∃ σ, ReadsAs L x σ then BitVec.ofNat 64 (Classical.choose h) else 0#64

theorem names_nameOf (L : PLay) (x : Nat) (hw : L.w ≤ 64) : Names L x (nameOf L x).toNat := by
  intro σ hσ hr
  have hex : ∃ σ, ReadsAs L x σ := ⟨σ, hσ, hr⟩
  unfold nameOf
  rw [dite_eq_left hex]
  have hs := Classical.choose_spec hex
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs.1 (Nat.pow_le_pow_right (by decide) hw))]
  exact readsAs_unique ⟨hσ, hr⟩ hs

/-! ## 2. The trace a table holds -/

/-- What a statement and a proof say of a trace's shape: the lane variables of each region of the
book, none when it is not active (`region_lane_vars`), the entry region and circuit variant, and the
sponge table's variables. -/
structure Shape where
  lvs : List (Option Nat)
  root : Nat
  obl : Bool
  spongeLg : Nat
  stateAbi : Option SemVmState.StateAbi := none
  /-- Distinguish no table from an explicitly reserved one-instance table
  when no active region has a hash port. -/
  spongePresent : Bool := spongeLg != 0

/-- A region's `2^lv` lanes in the table. -/
def readTab (G : Geom) (W : Nat → Nat) (src : SemSrc) (lv : Nat) : Tab :=
  (src, (List.range (2 ^ lv)).map fun u w =>
    BitVec.ofNat 64 (W (hostWord G.nv ⟨lv, wordVars (compile src), G.sel src, []⟩ w u)))

/-- The tables of the active regions, in the book's order. -/
def readTabs (G : Geom) (W : Nat → Nat) (srcs : List SemSrc) (lvs : List (Option Nat)) : List Tab :=
  (srcs.zip lvs).filterMap fun sl => sl.2.map (readTab G W sl.1)

/-- The trace with its tables and shape only: what the layouts depend on. -/
def shapeTrace (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) : Trace :=
  { tabs := readTabs G W b.srcs sh.lvs, entry := fun _ => 0, rootMode := b.rootMode, stateAbi := sh.stateAbi, root := sh.root, obl := sh.obl,
    arena := [], spongeLg := sh.spongeLg, sponge := fun _ _ => 0, comp := fun _ _ _ _ => 0,
    execPtr := fun _ _ _ _ => 0, arenaPtr := fun _ _ _ => 0, hashPtr := fun _ _ _ => 0 }

/-- **The trace a committed table holds.** -/
noncomputable def readTrace (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) : Trace :=
  let T := shapeTrace G b sh W
  let word (x : Nat) : BitVec 64 := BitVec.ofNat 64 (W x)
  let ptr (L : PLay) (k p u : Nat) : BitVec 64 := nameOf L (W (ptrWord L k p u))
  { T with
    entry := fun w => word (hostWord G.nv (entryHost G T) w 0)
    arena := (List.range (2 ^ (G.arena.logK - 1))).map fun j =>
      (word (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 0 j), word (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 1 j))
    sponge := fun j c => word (tgtWord G.nv sh.spongeLg (spongePart G) c j)
    comp := fun src p u c =>
      let t : Tab := (srcTab T.tabs src.regionId).getD (src, [])
      word (tgtWord G.nv (lg t.2.length) (compPort G t p ((compile t.1).alignedPorts.idxOf p)) c u)
    execPtr := fun W' => ptr (execLay G.sem (G.execP W') T.tabs W')
    arenaPtr := ptr (arenaLay G.sem G.arena G.arenaP T)
    hashPtr := ptr (hashLay G.sem G.hash G.hashP T) }

theorem mem_readTabs {G : Geom} {W : Nat → Nat} {srcs : List SemSrc} {lvs : List (Option Nat)} {t : Tab}
    (h : t ∈ readTabs G W srcs lvs) : ∃ src ∈ srcs, ∃ lv, t = readTab G W src lv := by
  obtain ⟨⟨src, olv⟩, hm, hs⟩ := List.mem_filterMap.mp h
  obtain ⟨lv, _, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨src, (List.of_mem_zip hm).1, lv, rfl⟩

theorem readTabs_ids (G : Geom) (W : Nat → Nat) : ∀ (srcs : List SemSrc) (lvs : List (Option Nat)),
    ((readTabs G W srcs lvs).map fun t => t.1.regionId).Sublist (srcs.map (·.regionId))
  | [], _ => by simp [readTabs]
  | _ :: _, [] => by simp [readTabs]
  | _ :: srcs, none :: lvs => (readTabs_ids G W srcs lvs).cons _
  | _ :: srcs, some _ :: lvs => (readTabs_ids G W srcs lvs).cons_cons _

theorem ofNat_word {W : Nat → Nat} (hW : ∀ x, W x < 2 ^ 64) (x : Nat) : (BitVec.ofNat 64 (W x)).toNat = W x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hW x)]

/-! ## 3. Shapes, books, runs -/

/-- What `PointerLinkCo::new` checks of a trace's shape, for the links it builds. -/
structure ShapeOk (G : Geom) (T : Trace) : Prop where
  exec : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] → entryVarsOf (execWs T.tabs W') ≤ 32
  arena : (arenaLink T).hosts ≠ [] → 1 ≤ G.arena.logK ∧ entryVarsOf [G.arena.logK - 1] ≤ 32
  hash : (hashLink T).hosts ≠ [] → G.hash.cols.length = 12 ∧ 6 + G.hash.stride + T.spongeLg ≤ G.hash.tv ∧
    1 ≤ T.spongeLg ∧ entryVarsOf [T.spongeLg] ≤ 32

theorem lay_w {L : PLay} {n : Nat} (hL : L.ws = chunkWidths n) (h1 : 1 ≤ n) (h : n ≤ 32) : L.w ≤ 64 := by
  unfold PLay.w
  rw [hL, (chunkWidths_spec n h1 h).1]; omega

/-- **Every table of 64-bit words holds the trace read off it.** -/
theorem placed_read (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64)
    (hids : (b.srcs.map (·.regionId)).Nodup) (hsh : ShapeOk G (readTrace G b sh W)) : Placed G W (readTrace G b sh W) := by
  have hidt : IdsNodup (readTabs G W b.srcs sh.lvs) := (readTabs_ids G W b.srcs sh.lvs).nodup hids
  refine ⟨fun t ht u hu w _ => ?_, fun _ w _ => (ofNat_word hW _).symm, fun _ => by simp [readTrace], fun _ j hj => ?_,
    fun _ j _ c _ => (ofNat_word hW _).symm, fun t ht p _ _ u _ c _ => ?_, fun W' hh hp k _ p _ u _ => ?_,
    fun hh k _ p _ u _ => ?_, fun hh k _ p _ u _ => ?_⟩
  · obtain ⟨src, _, lv, rfl⟩ := mem_readTabs ht
    have hlv : lg (readTab G W src lv).2.length = lv := by simp [readTab, lg_pow]
    rw [hlv] at hu
    have hword : laneWord (readTab G W src lv) u w =
        BitVec.ofNat 64 (W (hostWord G.nv ⟨lv, wordVars (compile src), G.sel src, []⟩ w u)) := by
      unfold laneWord readTab
      simp [hu]
    rw [hword, ofNat_word hW]
    unfold regGeo HiddenAdjacent.Geo.ah
    rw [hlv]; rfl
  · simp only [readTrace, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]
    exact ⟨(ofNat_word hW _).symm, (ofNat_word hW _).symm⟩
  · have ho : srcTab (readTabs G W b.srcs sh.lvs) t.1.regionId = some t := srcTab_own hidt ht
    have hc : (readTrace G b sh W).comp t.1 p u c = (fun t' : Tab => BitVec.ofNat 64 (W (tgtWord G.nv (lg t'.2.length)
        (compPort G t' p ((compile t'.1).alignedPorts.idxOf p)) c u)))
          ((srcTab (readTabs G W b.srcs sh.lvs) t.1.regionId).getD (t.1, [])) := rfl
    rw [hc, ho]
    exact (ofNat_word hW _).symm
  · exact names_nameOf _ _ (lay_w rfl (one_le_entryVarsOf _) (hsh.exec W' hh hp))
  · exact names_nameOf _ _ (lay_w rfl (one_le_entryVarsOf _) (hsh.arena hh).2)
  · exact names_nameOf _ _ (lay_w rfl (one_le_entryVarsOf _) (hsh.hash hh).2.2.2)

/-- **A book whose links a hiding proof checks.** -/
structure BookOk (b : SemBook) : Prop where
  cost : ∀ src ∈ b.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64
  fits : ∀ src ∈ b.srcs, regionFits (compile src) = true ∧ staticFits (compile src) = true
  rows : ∀ src ∈ b.srcs, rowsZero (compile src) = true
  ids : (b.srcs.map (·.regionId)).Nodup
  links : LinksWF b

/-- The checks of a book, on its sources: region ids and costs, and of every operation `tidyOp`
(`region_fits`) and the widths `wfOp` (`linksWF_of_ops`). -/
def bookTidy (b : SemBook) : Bool :=
  decide (b.srcs.map (·.regionId)).Nodup && b.srcs.all fun s =>
    decide (1 ≤ s.cost ∧ s.cost < 2 ^ 64) && (tidySrc s && s.ops.all (wfOp b s))

/-- Use the exact cell bound when the layout is certified separately, including
regions whose Twist cells are not allocated by a leading reservation. -/
theorem bookOk_of_bounds (b : SemBook) (ids : (b.srcs.map (·.regionId)).Nodup)
    (hs : ∀ s ∈ b.srcs, (1 ≤ s.cost ∧ s.cost < 2 ^ 64) ∧
      s.ops.all (tidyOp (compile s).circuit.numWords) = true ∧ s.ops.all (wfOp b s) = true) : BookOk b := by
  have hf := fun s h => region_fits s (hs s h).2.1
  exact ⟨fun s h => (hs s h).1, fun s h => ⟨(hf s h).1, (hf s h).2.1⟩, fun s h => (hf s h).2.2, ids,
    linksWF_of_ops b (List.all_eq_true.mpr fun s h => (hs s h).2.2)⟩

/-- **A book that passes the scan of its operations is one a hiding proof checks.** -/
theorem bookOk_of_ops (b : SemBook) (h : bookTidy b = true) : BookOk b := by
  unfold bookTidy at h
  rw [Bool.and_eq_true] at h
  refine bookOk_of_bounds b (of_decide_eq_true h.1) fun s hs => ?_
  have := List.all_eq_true.mp h.2 s hs
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  exact ⟨of_decide_eq_true this.1, tidySrc_sound s this.2.1, this.2.2⟩

/-- Its pointer links' layouts are valid, for every trace of its regions. -/
theorem layouts_of_ok {b : SemBook} (h : BookOk b) : BookLayoutsValid b :=
  bookLayoutsValid b (List.all_eq_true.mpr fun s hs => (h.fits s hs).1)

theorem rowsFit_of (T : Trace) (h : ∀ t ∈ T.tabs, rowsZero (compile t.1) = true) : RowsFit T := by
  intro t ht key hkey r hr t' _
  have := List.all_eq_true.mp (h t ht) key hkey
  rw [hr] at this
  have h0 : r = 0 := Nat.eq_of_beq_eq_true this
  rw [h0]; exact Nat.two_pow_pos _

section Runs

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- Some run of the proof is the program `prog` on `n` coins. -/
def IsRun (cs : List (Co R (List R))) (prog : VProg R (List R)) (n : Nat) : Prop :=
  ∃ (i : Nat) (hi : i < cs.length), cs[i].prog = prog ∧ cs[i].n = n

/-- **The proof has the run of every link coprocessor `sem_vm.rs` builds** for the trace, on the
canonical layouts of its geometry. -/
structure BookRuns (cs : List (Co R (List R))) (node : Nat → R) (G : Geom) (b : SemBook) (T : Trace) : Prop where
  exec : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] →
    IsRun cs (pointerProg (execLay G.sem (G.execP W') T.tabs W') node)
      (PLay.coins (R := R) (execLay G.sem (G.execP W') T.tabs W'))
  arena : (arenaLink T).hosts ≠ [] → IsRun cs (pointerProg (arenaLay G.sem G.arena G.arenaP T) node)
    (PLay.coins (R := R) (arenaLay G.sem G.arena G.arenaP T))
  hash : (hashLink T).hosts ≠ [] → IsRun cs (pointerProg (hashLay G.sem G.hash G.hashP T) node)
    (PLay.coins (R := R) (hashLay G.sem G.hash G.hashP T))
  adj : (∃ t ∈ T.tabs, regionLinks b T t ≠ []) → IsRun cs (adjProg node (adjLay G b T)) (adjLay G b T).coins
  aligned : (∃ t ∈ T.tabs, ∃ p ∈ (compile t.1).alignedPorts, ¬ isPerm p) →
    IsRun cs (alignedProg node (alignedLay G T)) (alignedLay G T).coins

end Runs

/-! ## 4. The bound -/

/-- The largest batch of the adjacent link: a group's lane batch or a host's reduction. -/
def adjBatch (L : AdjLink) : Nat := maxOf (L.groups.flatMap fun G => laneCost G :: G.hosts.map srcCost)

/-- The adjacent link's numerator. -/
def adjBound (L : AdjLink) : Nat :=
  maxOf (L.groups.map fun G => ((6 + L.C) + (G.pv + G.g.m) + wts G.hosts) + ((G.pv + G.g.m) * 3 + adjBatch L))

/-- The largest pair of a host batch and a companion batch of the aligned link. -/
def alignedBatch (L : ALink) : Nat :=
  maxOf (L.hosts.flatMap fun h => h.ports.map fun p =>
    (h.nvals - 1 + h.stride * 2) + (p.words.length - 1 + (p.tvars - h.m) * 2))

/-- The aligned link's numerator. -/
def alignedBound (L : ALink) : Nat := maxOf (L.hosts.map fun h => 6 + (h.m + alignedBatch L))

/-- **The numerator of the links' bound**: the largest over the coprocessors of the trace. -/
def linkBound (R : Type) [LawfulField R] (G : Geom) (b : SemBook) (T : Trace) : Nat :=
  max (maxOf ((execWidths T).map fun W' => PLay.X (R := R) (execLay G.sem (G.execP W') T.tabs W')))
    (max (PLay.X (R := R) (arenaLay G.sem G.arena G.arenaP T))
      (max (PLay.X (R := R) (hashLay G.sem G.hash G.hashP T))
        (max (adjBound (adjLay G b T)) (alignedBound (alignedLay G T)))))

theorem chunkWidths_short : (List.range 33).all (fun w => decide ((chunkWidths w).length ≤ 16)) = true := by
  kernel_decide

/-- A pointer of at most 32 bits has at most 16 chunks, so its rows need at most 19 nodes. -/
theorem lay_degree {L : PLay} {n : Nat} (hL : L.ws = chunkWidths n) (h : n ≤ 32) : L.D + 1 ≤ 19 := by
  have := of_decide_eq_true (List.all_eq_true.mp chunkWidths_short n (List.mem_range.mpr (by omega)))
  unfold PLay.D PLay.d
  rw [hL]; omega

theorem nodes_mono {R : Type} {node : Nat → R} [LawfulField R] {n k : Nat} (h : NodesDistinct node n) (hk : k ≤ n) :
    NodesDistinct node k := fun i j hi hj he => h i j (by omega) (by omega) he

section Main

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- A width with a host is a width of the trace's calls. -/
theorem width_mem (T : Trace) (W' : Nat) (h : (execLink T W').hosts ≠ []) : W' ∈ execWidths T := by
  obtain ⟨H, hH⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨lp, hlp, hsome⟩ := List.mem_filterMap.mp hH
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hlp
  cases hp : (compile t.1).lookupExecPorts.filter fun p => p.vals.length = W' with
  | nil => simp [hp, hostOf] at hsome
  | cons p ps =>
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp (show p ∈ (compile t.1).lookupExecPorts.filter fun p => p.vals.length = W' by
      rw [hp]; exact List.mem_cons_self)
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨p, hp1, of_decide_eq_true hp2⟩⟩)

/-- Recover the checked links separately so that a state entry can also
consume the arena reads for its return cell, root and public output spine. -/
theorem placed_link_runs (S : List R) (hS : S.Nodup) (h2 : Char2 R) (b : SemBook) (hb : BookOk b) (G : Geom)
    (T : Trace) (W : Nat → Nat) (hT : Placed G W T) (hsrc : ∀ t ∈ T.tabs, t.1 ∈ b.srcs) (hids : IdsNodup T.tabs)
    (hsh : ShapeOk G T) (Q : List R → R → Bool)
    (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R))) (hruns : BookRuns cs node G b T)
    : LinkRuns S Q cs (linkBound R G b T) b T := by
  have hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true ∧ staticFits (compile t.1) = true :=
    fun t ht => hb.fits _ (hsrc t ht)
  have hfit1 := fun t ht => (hfit t ht).1
  have hl : ∀ l ∈ tableLanes T.tabs, l.1 ∈ b.srcs := fun l hl => by
    obtain ⟨t, ht, i, hi, rfl⟩ := mem_tableLanes.mp hl
    exact hsrc t ht
  have hport := fun t ht => regionFits_parts (hfit1 t ht)
  have hn3 : NodesDistinct node 3 := nodes_mono hnd (by decide)
  refine linkRuns_of_runs h2 hS Q cs (linkBound R G b T) W hQ b hb.links T hl
    (fun W' hh hp => ?_) (fun hh => ?_) (fun hh => ?_) (fun hh => ?_) (fun hh => ?_)
  · obtain ⟨i, hi, hp1, hp2⟩ := hruns.exec W' hh hp
    have hw := hsh.exec W' hh hp
    obtain ⟨v1, v2, v3⟩ := accepted_valid (execLay_accepted G.sem (G.execP W') T.tabs W' hp hw fun t ht => (hport t ht).1)
    refine ⟨_, node, i, hi, hp1, hp2, ?_, h0, h1, hn3, nodes_mono hnd (lay_degree rfl hw), v1, v2, v3,
      placed_exec hT hfit W' hh hp⟩
    exact Nat.le_trans (le_maxOf _ _ (List.mem_map.mpr ⟨W', width_mem T W' hh, rfl⟩)) (Nat.le_max_left _ _)
  · obtain ⟨i, hi, hp1, hp2⟩ := hruns.arena hh
    obtain ⟨hk, hw⟩ := hsh.arena hh
    obtain ⟨v1, v2, v3⟩ := accepted_valid (arenaLay_accepted G.sem G.arena G.arenaP T hk hw (trace_entry_fits T)
      fun t ht => (hport t ht).2.1)
    refine ⟨_, node, i, hi, hp1, hp2, ?_, h0, h1, hn3, nodes_mono hnd (lay_degree rfl hw), v1, v2, v3,
      placed_arena hT hfit1 hh hw⟩
    unfold linkBound; omega
  · obtain ⟨i, hi, hp1, hp2⟩ := hruns.hash hh
    obtain ⟨hcols, htv, hs1, hw⟩ := hsh.hash hh
    obtain ⟨v1, v2, v3⟩ := accepted_valid (hashLay_accepted G.sem G.hash G.hashP T b hb.links hsrc hcols htv hw
      fun t ht => (hport t ht).2.2)
    refine ⟨_, node, i, hi, hp1, hp2, ?_, h0, h1, hn3, nodes_mono hnd (lay_degree rfl hw), v1, v2, v3,
      placed_hash hT hfit1 hh hcols hs1 hw⟩
    unfold linkBound; omega
  · obtain ⟨i, hi, hp1, hp2⟩ := hruns.adj hh
    refine ⟨adjLay G b T, node, i, hi, hp1, hp2, h0, h1, nodes_mono hnd (by decide),
      adjLay_wf G b T hids hfit (rowsFit_of T fun t ht => hb.rows _ (hsrc t ht)), adjBatch (adjLay G b T), ?_, ?_,
      placed_adj hT b hids hb.links hsrc hfit⟩
    · exact fun Gr hG => ⟨le_maxOf _ _ (List.mem_flatMap.mpr ⟨Gr, hG, List.mem_cons_self⟩), fun h hh =>
        le_maxOf _ _ (List.mem_flatMap.mpr ⟨Gr, hG, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h, hh, rfl⟩)⟩)⟩
    · intro Gr hG
      have := le_maxOf _ _ (List.mem_map.mpr ⟨Gr, hG, rfl⟩ : _ ∈ (adjLay G b T).groups.map fun G' =>
        ((6 + (adjLay G b T).C) + (G'.pv + G'.g.m) + wts G'.hosts) + ((G'.pv + G'.g.m) * 3 + adjBatch (adjLay G b T)))
      refine Nat.le_trans this ?_
      show adjBound (adjLay G b T) ≤ _
      unfold linkBound; omega
  · obtain ⟨i, hi, hp1, hp2⟩ := hruns.aligned hh
    refine ⟨alignedLay G T, node, i, hi, hp1, hp2, h0, h1, hn3, alignedLay_wf G T, alignedBatch (alignedLay G T), ?_, ?_,
      placed_aligned hT fun t ht => (hfit t ht).2⟩
    · exact fun h hh p hp => le_maxOf _ _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
    · intro h hh
      have := le_maxOf _ _ (List.mem_map.mpr ⟨h, hh, rfl⟩ : _ ∈ (alignedLay G T).hosts.map fun h' =>
        6 + (h'.m + alignedBatch (alignedLay G T)))
      refine Nat.le_trans this ?_
      show alignedBound (alignedLay G T) ≤ _
      unfold linkBound; omega

/-- **A trace the committed table holds is in the book's semantics, or the hiding verifier accepts
on few coins.** -/
theorem placed_trace_sound (S : List R) (hS : S.Nodup) (h2 : Char2 R) (b : SemBook) (hb : BookOk b) (G : Geom)
    (T : Trace) (W : Nat → Nat) (hT : Placed G W T) (hsrc : ∀ t ∈ T.tabs, t.1 ∈ b.srcs) (hids : IdsNodup T.tabs)
    (hsh : ShapeOk G T) (Q : List R → R → Bool)
    (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R) (h0 : node 0 = zero)
    (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R))) (hruns : BookRuns cs node G b T)
    (hSat : ∀ l ∈ tableLanes T.tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    ((∀ l ∈ tableLanes T.tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals ((compile l.1).record.map l.2))) ∧
      (T.entry entryWEn = BitVec.allOnes 64 → T.RootCopy entryRecord →
        BookSem b (heapOf T.arena) T.spongeRel (recOfVals (entryRecord.map T.entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G b T + 1) * S.length ^ Co.total cs := by
  refine hidden_trace_sound S hS b hb.cost T (fun l hl => ⟨?_, hSat l hl⟩) Q cs _
    (placed_link_runs S hS h2 b hb G T W hT hsrc hids hsh Q hQ node h0 h1 hnd cs hruns) bank A
  obtain ⟨t, ht, _, _, rfl⟩ := mem_tableLanes.mp hl
  exact hsrc t ht

/-- **A hiding `sem_vm` proof of a book, whatever table its prover committed.**

`W` is the committed table's words, `T = readTrace G b sh W` the trace it holds in the geometry `G`
of the proof's segments. If every lane of `T` satisfies its region's circuit and field rows (`hSat`:
the regions' coprocessors), a returned claim is judged against `W` (`hQ`: the opening), and the proof
has the run of each link coprocessor of the shape (`hruns`), then either every enabled lane's record,
and the entry's when the wiring copies it to the root, is in the book's semantics; or, for every bank
fixed before the coins and every prover, the hiding verifier accepts all the runs on at most
`(linkBound + 1) / |S|` of their coins. -/
theorem book_hidden_trace_sound (S : List R) (hS : S.Nodup) (h2 : Char2 R) (b : SemBook) (hb : BookOk b) (G : Geom)
    (sh : Shape) (W : Nat → Nat) (hW : ∀ x, W x < 2 ^ 64) (hsh : ShapeOk G (readTrace G b sh W))
    (Q : List R → R → Bool) (hQ : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 19) (cs : List (Co R (List R)))
    (hruns : BookRuns cs node G b (readTrace G b sh W))
    (hSat : ∀ l ∈ tableLanes (readTrace G b sh W).tabs, (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (bank : Nat → R) (A : List R → Adv R) :
    ((∀ l ∈ tableLanes (readTrace G b sh W).tabs, l.2 wEn = BitVec.allOnes 64 →
        BookSem b (heapOf (readTrace G b sh W).arena) (readTrace G b sh W).spongeRel
          (recOfVals ((compile l.1).record.map l.2))) ∧
      ((readTrace G b sh W).entry entryWEn = BitVec.allOnes 64 → (readTrace G b sh W).RootCopy entryRecord →
        BookSem b (heapOf (readTrace G b sh W).arena) (readTrace G b sh W).spongeRel
          (recOfVals (entryRecord.map (readTrace G b sh W).entry)))) ∨
    ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs [])).length * S.length
      ≤ (linkBound R G b (readTrace G b sh W) + 1) * S.length ^ Co.total cs :=
  placed_trace_sound S hS h2 b hb G _ W (placed_read G b sh W hW hb.ids hsh)
    (fun t ht => by obtain ⟨src, hs, lv, rfl⟩ := mem_readTabs ht; exact hs)
    ((readTabs_ids G W b.srcs sh.lvs).nodup hb.ids) hsh Q hQ node h0 h1 hnd cs hruns hSat bank A

end Main

/-! ## 5. The hiding sponge's geometry -/

/-- The hiding sponge's segment (`keccak_zk_instance`, `keccak_zk_record_words`): `2^lh` instances of
`25 (rounds + 1)` words in slots of a power of two, the record the first eight words and the first
four of the last state. -/
def zkHash (rounds lh sel : Nat) : HashGeo :=
  ⟨6 + lg (25 * (rounds + 1)) + lh, sel, lg (25 * (rounds + 1)),
    (List.range 8 ++ (List.range 4).map (25 * rounds + ·)).map (64 * ·)⟩

/-- That geometry passes the hash link's checks for a sponge table of `2^lh` instances, `1 ≤ lh ≤ 32`. -/
theorem zkHash_ok (rounds lh sel : Nat) (h1 : 1 ≤ lh) (h : lh ≤ 32) :
    (zkHash rounds lh sel).cols.length = 12 ∧ 6 + (zkHash rounds lh sel).stride + lh ≤ (zkHash rounds lh sel).tv ∧
      1 ≤ lh ∧ entryVarsOf [lh] ≤ 32 :=
  ⟨rfl, Nat.le_refl _, h1, by rw [entryVarsOf_one]; omega⟩

/-! ## 6. A call with no active target -/

/-- **An enabled call at a width no active region's records have**: the exec link of that width does
not hold, and the host of the adjacent link that refuses it is the region's empty-table host. -/
theorem tooth_unbacked_call (b : SemBook) (T : Trace) (t : Tab) (ht : t ∈ T.tabs) (p : Port)
    (hp : p ∈ (compile t.1).lookupExecPorts) (hno : execParts T.tabs p.vals.length = []) (w : Nat → BitVec 64)
    (hw : w ∈ t.2) (hen : (w p.en).getLsbD 0 = true) :
    ¬ (execLink T p.vals.length).Ok ∧ ¬ (emptyTargetLink t p.vals.length).Ok ∧
      (emptyTargetLink t p.vals.length, false) ∈ regionLinks b T t := by
  have hpf : p ∈ (compile t.1).lookupExecPorts.filter fun p' => p'.vals.length = p.vals.length :=
    List.mem_filter.mpr ⟨hp, by simp⟩
  obtain ⟨e, he, hne⟩ := portWords_head (exec_shape ((execPorts_kinds _ p).mpr (Or.inl hp))).2 hen
  refine ⟨fun hok => ?_, fun hok => ?_, empty_mem b T t (List.mem_mergeSort.mpr (List.mem_filter.mpr
    ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩), by rw [hno]; rfl⟩))⟩
  · have hH : (⟨t.2, (compile t.1).lookupExecPorts.filter fun p' => p'.vals.length = p.vals.length⟩ : Host)
        ∈ (execLink T p.vals.length).hosts :=
      List.mem_filterMap.mpr ⟨(t.2, (compile t.1).lookupExecPorts), List.mem_map.mpr ⟨t, ht, rfl⟩, hostOf_mem hpf⟩
    obtain ⟨j, hj⟩ := hok.mem hH hpf hw hen
    have hj' : execEntry T.tabs p.vals.length j = portWords p w := hj
    rw [execEntry_no_parts _ _ (by rw [hno]; rfl)] at hj'
    exact hne (replicate_head hj' he)
  · obtain ⟨j, hj⟩ := hok.mem (H := ⟨t.2, (compile t.1).lookupExecPorts.filter fun p' => p'.vals.length = p.vals.length⟩)
      List.mem_cons_self hpf hw hen
    exact hne (replicate_head hj he)

#assert_std_axioms readsAs_unique placed_read bookOk_of_bounds bookOk_of_ops placed_link_runs placed_trace_sound book_hidden_trace_sound zkHash_ok
  tooth_unbacked_call

end PanZk.Zkvm.HiddenBookSound
