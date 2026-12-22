-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenPointer
import PanZk.Zkvm.FixedPointSemVmVerifier
import PanZk.Zkvm.SbpfCallRegions
import PanZk.Zkvm.SolanaSquaredBook.Program
import Dsig.Tactics.KernelDecide

/-! # `PanZk.Zkvm.SemVmHiddenLayoutWf` — the pointer links' layouts of a hiding `sem_vm` proof are valid

`SemVmHiddenPointer.pointer_bound` takes a layout `PLay` with `RowValid`, `PartsValid` and
`EntryValid`: what `PointerLinkCo::new` (`dsig_slab::pointer_link`) requires of the target, the hosts
and the chunk widths. Here those are discharged for the layouts `sem_vm.rs` builds
(`link_parts`, `link_hosts`, `exec_parts`, `arena_target`, `build_zk_link`).

* `chunkWidths`: Rust `PointerLinkCo::chunk_widths`, the fewest chunks of a `w`-bit pointer with
  `Σ 2^w_i ≤ 64`, as even as possible, widest first. `chunkWidths_spec`: for `1 ≤ w ≤ 32` they sum to
  `w`, there is at least one, each is at most 6 bits, each chunk's one-hot bits start at a multiple
  of its size and all of them fit one 64-bit word.
* `Accepted`: the checks of `PointerLinkCo::new`, `LinkTarget::fits` and
  `PointerLinkCo::check` on a layout's numbers (a decidable proposition). `accepted_rowValid`,
  `accepted_partsValid`, `accepted_entryValid`: a layout the constructor accepts is valid.
* `execLay`, `arenaLay`, `hashLay`: the layouts of the exec link of a record width, the arena link
  and the hash link of a trace, from the geometry of its table (`SemGeo`: the table's variables and
  each segment's selector; a region's lane has `wordVars` word variables, `transparent_word_vars`).
  The hosts and the parts are in the order of `SemVmLinks.execLink`, `arenaLink`, `hashLink`.
* `execLay_accepted`, `arenaLay_accepted`, `hashLay_accepted`: these are accepted when the
  placement's pointer has at most 32 bits and every word a port reads is a word of its lane
  (`portsFit`: `en_word < words`, `coord_words < words` of `check`).
* `bookFits`: every port of every region of a book reads words of its lane; `entry_fits`: so do the
  entry's arena ports, in each root mode. `callBook_fits`, `solanaSquaredStep_fits`: the sBPF call
  book and the SolanaSquared step book meet it, by the kernel's evaluation.
  `SemVmHiddenLayoutWfFixedPoint` has the fixed-point verifier's book, whose largest region the
  kernel reads in four passes (`regionFits_of_bound`).
* `bookLayoutsValid` (`BookLayoutsValid`): for a book that meets `bookFits` and any trace of its
  regions, the three layouts are `RowValid`, `PartsValid` and `EntryValid`; `callBook_layouts`,
  `solanaSquaredStep_layouts`.
-/

namespace PanZk.Zkvm.HiddenLayoutWf

set_option autoImplicit false

open Dsig.Piop.PointerLink (entryVarsOf sizeSum rustOrder rust_order_mem clog2_spec)
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenPointer (PLay PHost TPart)

/-! ## 1. Chunk widths -/

/-- `d` widths of a `w`-bit pointer, as even as possible, widest first. -/
def evenWidths (w d : Nat) : List Nat := (List.range d).map fun i => w / d + if i < w % d then 1 else 0

/-- The first `d`, counting up, whose even widths fit 64 one-hot bits. -/
def chunkFind (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, d =>
    if ((evenWidths w d).map (2 ^ ·)).sum ≤ 64 then evenWidths w d else chunkFind w fuel (d + 1)

/-- `PointerLinkCo::chunk_widths`. -/
def chunkWidths (w : Nat) : List Nat := chunkFind w w 1

/-- What the row side and the entry side read of the chunk widths of a `w`-bit pointer. -/
def chunksOk (w : Nat) (ws : List Nat) : Bool :=
  decide (ws.sum = w) && decide (0 < ws.length) && (List.range ws.length).all fun i =>
    decide (ws.getD i 0 ≤ 6) && decide (((ws.take i).map (2 ^ ·)).sum % 2 ^ ws.getD i 0 = 0) &&
      decide (((ws.take i).map (2 ^ ·)).sum + 2 ^ ws.getD i 0 ≤ 64)

theorem chunkWidths_all : (List.range 33).all (fun w => w == 0 || chunksOk w (chunkWidths w)) = true := by
  kernel_decide

/-- **The chunk widths of a pointer of 1 to 32 bits**: they sum to its width, there is one at
least, and chunk `i` has at most 6 bits, starts at a multiple of its size and ends within 64 bits. -/
theorem chunkWidths_spec (w : Nat) (h1 : 1 ≤ w) (h32 : w ≤ 32) :
    (chunkWidths w).sum = w ∧ 0 < (chunkWidths w).length ∧ ∀ i, i < (chunkWidths w).length →
      (chunkWidths w).getD i 0 ≤ 6 ∧
      (((chunkWidths w).take i).map (2 ^ ·)).sum % 2 ^ (chunkWidths w).getD i 0 = 0 ∧
      (((chunkWidths w).take i).map (2 ^ ·)).sum + 2 ^ (chunkWidths w).getD i 0 ≤ 64 := by
  have h := List.all_eq_true.mp chunkWidths_all w (List.mem_range.mpr (by omega))
  have hw : (w == 0) = false := by
    cases hb : (w == 0) with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
  rw [hw, Bool.false_or] at h
  unfold chunksOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1, h.1.2, fun i hi => ⟨(h.2 i hi).1.1, (h.2 i hi).1.2, (h.2 i hi).2⟩⟩

/-! ## 2. What `PointerLinkCo::new` accepts -/

/-- A target part as `TargetPart::fits` reads its variables: a slot holds a word, and the slots of
all entries are in the segment. -/
def partOk (t : TPart) : Prop := 6 ≤ t.sv ∧ t.sv + t.wk ≤ t.tv

/-- A host as `PointerLinkCo::check` reads it: its lanes hold words, its ports are indexed by `pv`
bits, and each port has `C` coordinate words, all of them words of a lane. -/
def hostOk (C : Nat) (h : PHost) : Prop :=
  6 ≤ h.st ∧ h.ports.length ≤ 2 ^ h.pv ∧
    ∀ q ∈ h.ports, q.2.length = C ∧ q.1 < 2 ^ (h.st - 6) ∧ ∀ x ∈ q.2, x < 2 ^ (h.st - 6)

/-- **A layout `PointerLinkCo::new` accepts**: every part fits, the placement's pointer has at most
32 bits (`LinkTarget::fits`), the chunk widths are `chunk_widths` of it, and every host passes
`check`. -/
structure Accepted (L : PLay) : Prop where
  parts : ∀ t ∈ L.parts, partOk t
  entry : entryVarsOf L.pws ≤ 32
  widths : L.ws = chunkWidths (entryVarsOf L.pws)
  hosts : ∀ h ∈ L.hosts, hostOk L.C h

instance (t : TPart) : Decidable (partOk t) := by unfold partOk; infer_instance
instance (C : Nat) (h : PHost) : Decidable (hostOk C h) := by unfold hostOk; infer_instance

theorem one_le_entryVarsOf (ws : List Nat) : 1 ≤ entryVarsOf ws := Nat.le_max_left _ _

theorem chunks_of_accepted {L : PLay} (h : Accepted L) :
    L.ws.sum = entryVarsOf L.pws ∧ 0 < L.ws.length ∧ ∀ i, i < L.ws.length →
      L.ws.getD i 0 ≤ 6 ∧ ((L.ws.take i).map (2 ^ ·)).sum % 2 ^ L.ws.getD i 0 = 0 ∧
      ((L.ws.take i).map (2 ^ ·)).sum + 2 ^ L.ws.getD i 0 ≤ 64 := by
  rw [h.widths]
  exact chunkWidths_spec _ (one_le_entryVarsOf _) h.entry

theorem host_mem (L : PLay) (k : Nat) (hk : k < L.K) : L.host k ∈ L.hosts := by
  have hk' : k < L.hosts.length := hk
  have : L.host k = L.hosts[k] := by
    unfold PLay.host
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
  rw [this]; exact List.getElem_mem hk'

theorem part_mem (L : PLay) (k : Nat) (hk : k < L.parts.length) : L.part k ∈ L.parts := by
  have : L.part k = L.parts[k] := by
    unfold PLay.part
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [this]; exact List.getElem_mem hk

theorem port_mem (h : PHost) (p : Nat) (hp : p < h.P) : (h.enW p, h.coW p) ∈ h.ports := by
  have hp' : p < h.ports.length := hp
  have : (h.enW p, h.coW p) = h.ports[p] := by
    unfold PHost.enW PHost.coW
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']; rfl
  rw [this]; exact List.getElem_mem hp'

/-- **A layout the constructor accepts is valid on the row side.** -/
theorem accepted_rowValid {L : PLay} (h : Accepted L) : L.RowValid := by
  obtain ⟨-, hlen, hch⟩ := chunks_of_accepted h
  refine ⟨fun k hk => (h.hosts _ (host_mem L k hk)).1, fun k hk => (h.hosts _ (host_mem L k hk)).2.1,
    fun k hk p hp col hcol => ?_, fun k hk p hp => ((h.hosts _ (host_mem L k hk)).2.2 _ (port_mem _ p hp)).1,
    fun i hi => (hch i hi).1, fun i hi => (hch i hi).2.1, fun i hi => (hch i hi).2.2, hlen⟩
  obtain ⟨hlenq, hen, hco⟩ := (h.hosts _ (host_mem L k hk)).2.2 _ (port_mem _ p hp)
  show ((L.host k).enW p :: (L.host k).coW p).getD col 0 < _
  cases col with
  | zero => exact hen
  | succ c =>
    have hc : c < ((L.host k).coW p).length := by rw [hlenq]; omega
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    exact hco _ (List.getElem_mem hc)

theorem pow_le_sizeSum (ws : List Nat) (k : Nat) : ∀ order : List Nat, k ∈ order → 2 ^ ws.getD k 0 ≤ sizeSum ws order
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    show _ ≤ 2 ^ ws.getD a 0 + sizeSum ws l
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (pow_le_sizeSum ws k l h) (Nat.le_add_left _ _)

/-- A part's entry variables are at most the pointer's. -/
theorem le_entryVarsOf (ws : List Nat) (k : Nat) (hk : k < ws.length) : ws.getD k 0 ≤ entryVarsOf ws := by
  have h1 := pow_le_sizeSum ws k (rustOrder ws) ((rust_order_mem ws k).mpr hk)
  have h2 := clog2_spec (sizeSum ws (rustOrder ws))
  have h3 : ws.getD k 0 ≤ Dsig.Piop.PointerLink.clog2 (sizeSum ws (rustOrder ws)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h1 h2)
  exact Nat.le_trans h3 (Nat.le_max_right _ _)

/-- **A layout the constructor accepts is valid on the parts' side.** -/
theorem accepted_partsValid {L : PLay} (h : Accepted L) : L.PartsValid := by
  refine ⟨fun k hk => (h.parts _ (part_mem L k hk)).1, fun k hk => (h.parts _ (part_mem L k hk)).2, fun k hk => ?_⟩
  have hw : L.w = entryVarsOf L.pws := (chunks_of_accepted h).1
  rw [hw, ← HiddenPointer.pws_getD L k hk]
  exact le_entryVarsOf L.pws k (by simpa [PLay.pws] using hk)

/-- **A layout the constructor accepts is valid on the entry side.** -/
theorem accepted_entryValid {L : PLay} (h : Accepted L) : L.EntryValid :=
  ⟨(chunks_of_accepted h).1, by rw [show L.w = entryVarsOf L.pws from (chunks_of_accepted h).1]; have := h.entry; omega⟩

/-- A layout the constructor accepts meets the three validity hypotheses of `pointer_bound`. -/
theorem accepted_valid {L : PLay} (h : Accepted L) : L.RowValid ∧ L.PartsValid ∧ L.EntryValid :=
  ⟨accepted_rowValid h, accepted_partsValid h, accepted_entryValid h⟩

/-- `chunk_widths` has no answer for a pointer of no bits, or of more than 32. -/
theorem chunkWidths_none : chunkWidths 0 = [] ∧ chunkWidths 33 = [] := by kernel_decide

/-- A port that reads a word past its lane: such a layout is not `RowValid` (here one word a lane,
and an `en` word 1). -/
theorem tooth_word_outside_lane :
    ¬ (⟨10, [⟨8, 0, 1, 6, [0]⟩], false, [1], [⟨1, 6, 0, 0, 0, [(1, [0])]⟩]⟩ : PLay).RowValid := by
  intro h
  have := h.words 0 (by decide) 0 (by decide) 0 (by decide)
  exact absurd this (by decide)

/-! ## 3. The layouts `sem_vm.rs` builds -/

/-- `transparent_word_vars` of a region's lane. -/
def wordVars (r : CompiledSemRegion) : Nat := lg r.circuit.numWords

/-- The geometry of a proof's table as far as the pointer links read it: its variables, and the
selector of each region's segment. -/
structure SemGeo where
  nv : Nat
  sel : SemSrc → Nat

/-- A port as a host row reads it: the `en` word, then the coordinate words
(`LinkPort::coord_words`: the columns, then the address). -/
def portRow (p : Port) : Nat × List Nat := (p.en, p.vals ++ p.addr.toList)

/-- A host of `2^m` lanes of `2^wv` words with `ports`, unless it has none (`link_hosts`). -/
def mkHost (m wv sel psel : Nat) : List Port → Option PHost
  | [] => none
  | p :: ps => some ⟨m, 6 + wv, sel, psel, lg (p :: ps).length, (p :: ps).map portRow⟩

/-- The host of a region's table for its ports of one kind: `2^lg(lanes)` lanes of `2^wordVars`
words. `psel` is the selector of the region's pointer segment for that kind. -/
def tabHost (G : SemGeo) (psel : SemSrc → Nat) (t : SemSrc × List (Nat → BitVec 64)) (ports : List Port) :
    Option PHost :=
  mkHost (lg t.2.length) (wordVars (compile t.1)) (G.sel t.1) (psel t.1) ports

/-- The exec link's part of a region (`exec_parts`): a lane is an entry and a slot, the record's
words are the columns. -/
def execPart (G : SemGeo) (t : SemSrc × List (Nat → BitVec 64)) : TPart :=
  ⟨6 + wordVars (compile t.1) + lg t.2.length, G.sel t.1, lg t.2.length, 6 + wordVars (compile t.1),
    (compile t.1).record.map (64 * ·)⟩

/-- **The layout of the exec link of record width `W`** (`link_parts(LinkKind::Exec(W))`). -/
def execLay (G : SemGeo) (psel : SemSrc → Nat) (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat) : PLay :=
  ⟨G.nv, (execParts tabs W).map (execPart G), false, chunkWidths (entryVarsOf (execWs tabs W)),
    tabs.filterMap fun t => tabHost G psel t ((compile t.1).lookupExecPorts.filter fun p => p.vals.length = W)⟩

/-- The arena's segment (`2^logK` words) and the entry's, with the entry's pointer segment. -/
structure ArenaGeo where
  logK : Nat
  sel : Nat
  esel : Nat
  epsel : Nat

/-- **The layout of the arena link** (`arena_target`: pair cells of two words, indexed; the entry
is the first host). -/
def arenaLay (G : SemGeo) (A : ArenaGeo) (psel : SemSrc → Nat) (T : Trace) : PLay :=
  ⟨G.nv, [⟨6 + A.logK, A.sel, A.logK - 1, 7, [0, 64]⟩], true, chunkWidths (entryVarsOf [A.logK - 1]),
    (mkHost 0 (lg (entryCircuit T.rootMode T.obl).numWords) A.esel A.epsel (entryArenaPorts T.rootMode T.obl)).toList ++
      T.tabs.filterMap fun t => tabHost G psel t (compile t.1).arenaPorts⟩

/-- The sponge's segment in the hiding layout: its variables, its selector, the word variables of
an instance's slot (`keccak_zk_instance`) and the bit offsets of the record's twelve words
(`keccak_zk_record_words`). -/
structure HashGeo where
  tv : Nat
  sel : Nat
  stride : Nat
  cols : List Nat

/-- **The layout of the hash link** (`build_zk_link(LinkKind::Hash)`). -/
def hashLay (G : SemGeo) (H : HashGeo) (psel : SemSrc → Nat) (T : Trace) : PLay :=
  ⟨G.nv, [⟨H.tv, H.sel, T.spongeLg, 6 + H.stride, H.cols⟩], false, chunkWidths (entryVarsOf [T.spongeLg]),
    T.tabs.filterMap fun t => tabHost G psel t (compile t.1).lookupHashPorts⟩

/-! ## 4. The ports' words are words of a lane -/

/-- Every word of the port is below `2^wv`. -/
def portFits (wv : Nat) (p : Port) : Bool :=
  decide (p.en < 2 ^ wv) && p.vals.all (fun x => decide (x < 2 ^ wv)) && p.addr.all (fun a => decide (a < 2 ^ wv))

def portsFit (wv : Nat) (ps : List Port) : Bool := ps.all (portFits wv)

theorem portRow_fits {wv : Nat} {p : Port} (h : portFits wv p = true) :
    (portRow p).1 < 2 ^ wv ∧ ∀ x ∈ (portRow p).2, x < 2 ^ wv := by
  unfold portFits at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨of_decide_eq_true h1, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact of_decide_eq_true (List.all_eq_true.mp h2 x hx)
  · cases ha : p.addr with
    | none => rw [ha] at hx; exact absurd hx List.not_mem_nil
    | some a =>
      rw [ha] at hx h3
      have hxa : x = a := List.mem_singleton.mp hx
      have h3' : decide (a < 2 ^ wv) = true := h3
      rw [hxa]; exact of_decide_eq_true h3'

theorem portRow_length (p : Port) : (portRow p).2.length = portWidth p := by
  show (p.vals ++ p.addr.toList).length = _
  unfold portWidth
  cases p.addr <;> simp

/-- A host of ports that fit their lanes and have `C` coordinates passes `check`. -/
theorem mkHost_ok {m wv sel psel C : Nat} {ports : List Port} {h : PHost} (hh : mkHost m wv sel psel ports = some h)
    (hfit : portsFit wv ports = true) (hC : ∀ p ∈ ports, portWidth p = C) : hostOk C h := by
  cases ports with
  | nil => exact absurd hh (by simp [mkHost])
  | cons p ps =>
    simp only [mkHost, Option.some.injEq] at hh
    subst hh
    refine ⟨Nat.le_add_right 6 wv, ?_, fun q hq => ?_⟩
    · show ((p :: ps).map portRow).length ≤ 2 ^ lg (p :: ps).length
      rw [List.length_map]; exact le_two_pow_lg _
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hq
      have hf := portRow_fits (List.all_eq_true.mp hfit p' hp')
      have hst : 6 + wv - 6 = wv := by omega
      show (portRow p').2.length = C ∧ (portRow p').1 < 2 ^ (6 + wv - 6) ∧ ∀ x ∈ (portRow p').2, x < 2 ^ (6 + wv - 6)
      rw [hst]
      exact ⟨by rw [← hC p' hp']; exact portRow_length p', hf.1, hf.2⟩

/-! ## 5. The layouts are accepted -/

theorem execLay_pws (G : SemGeo) (psel : SemSrc → Nat) (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat) :
    (execLay G psel tabs W).pws = execWs tabs W := by
  show ((execParts tabs W).map (execPart G)).map (·.wk) = (execParts tabs W).map fun t => lg t.2.length
  rw [List.map_map]; rfl

theorem execLay_C (G : SemGeo) (psel : SemSrc → Nat) (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat)
    (hparts : execParts tabs W ≠ []) : (execLay G psel tabs W).C = W := by
  obtain ⟨t, ts, hts⟩ := List.exists_cons_of_ne_nil hparts
  have ht : t ∈ execParts tabs W := by rw [hts]; exact List.mem_cons.mpr (Or.inl rfl)
  have hW : (compile t.1).record.length = W := of_decide_eq_true (List.mem_filter.mp ht).2
  show ((((execParts tabs W).map (execPart G)).getD 0 ⟨0, 0, 0, 6, []⟩).cols.length + if false then 1 else 0) = W
  rw [hts]
  show ((compile t.1).record.map (64 * ·)).length + 0 = W
  rw [List.length_map, hW, Nat.add_zero]

/-- **The exec link's layout is accepted**, for a width some region's record has, when the
placement's pointer has at most 32 bits and the regions' lookup call ports fit their lanes. -/
theorem execLay_accepted (G : SemGeo) (psel : SemSrc → Nat) (tabs : List (SemSrc × List (Nat → BitVec 64))) (W : Nat)
    (hparts : execParts tabs W ≠ []) (hw : entryVarsOf (execWs tabs W) ≤ 32)
    (hfit : ∀ t ∈ tabs, portsFit (wordVars (compile t.1)) (compile t.1).lookupExecPorts = true) :
    Accepted (execLay G psel tabs W) := by
  refine ⟨fun t ht => ?_, by rw [execLay_pws]; exact hw,
    congrArg (fun x => chunkWidths (entryVarsOf x)) (execLay_pws G psel tabs W).symm, fun h hh => ?_⟩
  · obtain ⟨t', _, rfl⟩ := List.mem_map.mp ht
    exact ⟨Nat.le_add_right 6 _, Nat.le_refl _⟩
  · obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp hh
    rw [execLay_C G psel tabs W hparts]
    refine mkHost_ok hsome
      (List.all_eq_true.mpr fun p hp => List.all_eq_true.mp (hfit t ht) p (List.mem_filter.mp hp).1) fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    rw [portWidth_none (exec_shape ((execPorts_kinds _ p).mpr (Or.inl hp1))).1]
    exact of_decide_eq_true hp2

theorem arenaPort_width {r : CompiledSemRegion} {p : Port} (hp : p ∈ r.arenaPorts) : portWidth p = 3 := by
  rcases mem_arenaPorts.mp hp with ⟨en, a, f, s, _, rfl⟩ | ⟨en, ptr, cells, c, _, _, rfl⟩ <;> rfl

theorem entryPort_width (rm : SemRootMode) (obl : Bool) {p : Port} (hp : p ∈ entryArenaPorts rm obl) :
    portWidth p = 3 := by
  cases rm with
  | retWord => simp [entryArenaPorts] at hp
  | arenaHashPtr =>
    simp only [entryArenaPorts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

/-- **The arena link's layout is accepted** when the arena has a pair cell, its pointer has at
most 32 bits, and the entry's and the regions' arena ports fit their lanes. -/
theorem arenaLay_accepted (G : SemGeo) (A : ArenaGeo) (psel : SemSrc → Nat) (T : Trace) (hk : 1 ≤ A.logK)
    (hw : entryVarsOf [A.logK - 1] ≤ 32)
    (hentry : portsFit (lg (entryCircuit T.rootMode T.obl).numWords) (entryArenaPorts T.rootMode T.obl) = true)
    (hfit : ∀ t ∈ T.tabs, portsFit (wordVars (compile t.1)) (compile t.1).arenaPorts = true) :
    Accepted (arenaLay G A psel T) := by
  refine ⟨fun t ht => ?_, hw, rfl, fun h hh => ?_⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact ⟨by show 6 ≤ 7; decide, by show 7 + (A.logK - 1) ≤ 6 + A.logK; omega⟩
  · rcases List.mem_append.mp hh with hh | hh
    · exact mkHost_ok (Option.mem_def.mp (Option.mem_toList.mp hh)) hentry fun p hp => entryPort_width _ _ hp
    · obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp hh
      exact mkHost_ok hsome (hfit t ht) fun p hp => arenaPort_width hp

/-- **The hash link's layout is accepted** for a book whose links' widths agree, when the record
has its twelve columns, the instances' slots are in the sponge's segment, its pointer has at most
32 bits and the regions' lookup hash ports fit their lanes. -/
theorem hashLay_accepted (G : SemGeo) (H : HashGeo) (psel : SemSrc → Nat) (T : Trace) (b : SemBook)
    (hwf : LinksWF b) (hsrc : ∀ t ∈ T.tabs, t.1 ∈ b.srcs) (hcols : H.cols.length = 12)
    (htv : 6 + H.stride + T.spongeLg ≤ H.tv) (hw : entryVarsOf [T.spongeLg] ≤ 32)
    (hfit : ∀ t ∈ T.tabs, portsFit (wordVars (compile t.1)) (compile t.1).lookupHashPorts = true) :
    Accepted (hashLay G H psel T) := by
  refine ⟨fun t ht => ?_, hw, rfl, fun h hh => ?_⟩
  · obtain rfl := List.mem_singleton.mp ht
    exact ⟨Nat.le_add_right 6 _, htv⟩
  · obtain ⟨t, ht, hsome⟩ := List.mem_filterMap.mp hh
    have hC : (hashLay G H psel T).C = 12 := by
      show H.cols.length + 0 = 12
      rw [hcols]
    rw [hC]
    refine mkHost_ok hsome (hfit t ht) fun p hp => ?_
    have hw12 := (hwf t.1 (hsrc t ht)).2.1 p hp
    obtain ⟨en, ins, outs, _, rfl⟩ := mem_lookupHashPorts hp
    rw [portWidth_none rfl]; exact hw12

/-! ## 6. Books -/

/-- Every word a region's pointer-link ports read is a word of its lane. -/
def regionFits (r : CompiledSemRegion) : Bool :=
  portsFit (wordVars r) (r.lookupExecPorts ++ r.arenaPorts ++ r.lookupHashPorts)

/-- **The ports of every region of the book read words of their lanes.** -/
def bookFits (b : SemBook) : Bool := b.srcs.all fun s => regionFits (compile s)

theorem bookFits_ports {b : SemBook} (h : bookFits b = true) {s : SemSrc} (hs : s ∈ b.srcs) :
    portsFit (wordVars (compile s)) (compile s).lookupExecPorts = true ∧
      portsFit (wordVars (compile s)) (compile s).arenaPorts = true ∧
      portsFit (wordVars (compile s)) (compile s).lookupHashPorts = true := by
  have hr : regionFits (compile s) = true := List.all_eq_true.mp h s hs
  unfold regionFits portsFit at hr
  rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hr
  exact ⟨hr.1.1, hr.1.2, hr.2⟩

theorem portFits_mono {a b : Nat} (h : a ≤ b) {p : Port} (hp : portFits a p = true) : portFits b p = true := by
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  unfold portFits at hp ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at hp ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨⟨decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h1) hpow), List.all_eq_true.mpr fun x hx =>
    decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp h2 x hx)) hpow)⟩, ?_⟩
  cases ha : p.addr with
  | none => rfl
  | some c =>
    rw [ha] at h3
    have h3' : decide (c < 2 ^ a) = true := h3
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h3') hpow)

theorem portsFit_mono {a b : Nat} (h : a ≤ b) {ps : List Port} (hp : portsFit a ps = true) : portsFit b ps = true :=
  List.all_eq_true.mpr fun p hm => portFits_mono h (List.all_eq_true.mp hp p hm)

/-- A lane has its two epilogue words after `fuel_out`. -/
theorem fuelOut_le_numWords (src : SemSrc) : (compile src).fuelOutWord + 2 ≤ (compile src).circuit.numWords := by
  show (materialize (run2 src).1.status (run2 src).1).2.next + 2 ≤
    (if (run2 src).2.nslot = 0 then (materialize (run2 src).1.status (run2 src).1).2.next + 2
      else max ((materialize (run2 src).1.status (run2 src).1).2.next + 2)
        (src.slotBase + 8 * 2 ^ SemReg.clog2 (run2 src).2.nslot))
  split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

/-- **A region's ports fit its lane when they fit `2^(k+1)` words and the lane has more than `2^k`**:
the three port lists and `fuel_out` are read off the compiled region one at a time, without its
word count. -/
theorem regionFits_of_bound (src : SemSrc) (k : Nat) (hlow : 2 ^ k < (compile src).fuelOutWord + 2)
    (he : portsFit (k + 1) (compile src).lookupExecPorts = true)
    (ha : portsFit (k + 1) (compile src).arenaPorts = true)
    (hh : portsFit (k + 1) (compile src).lookupHashPorts = true) : regionFits (compile src) = true := by
  have h1 : 2 ^ k < 2 ^ wordVars (compile src) :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlow (fuelOut_le_numWords src)) (le_two_pow_lg _)
  have hk : k + 1 ≤ wordVars (compile src) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  unfold regionFits portsFit
  rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨portsFit_mono hk he, portsFit_mono hk ha⟩, portsFit_mono hk hh⟩

/-- **The entry's arena ports read words of the entry**, in each root mode. -/
theorem entry_fits (rm : SemRootMode) (obl : Bool) :
    portsFit (lg (entryCircuit rm obl).numWords) (entryArenaPorts rm obl) = true := by
  cases rm <;> cases obl <;> kernel_decide

/-- The three validity hypotheses of `pointer_bound`. -/
def Valid (L : PLay) : Prop := L.RowValid ∧ L.PartsValid ∧ L.EntryValid

/-- **The pointer links' layouts of every trace of the book's regions are valid**: the exec link
of each width some region's record has, the arena link, and the hash link, in any geometry, when
each placement's pointer has at most 32 bits (and the arena has a pair cell, the sponge's record
its twelve columns inside the sponge's segment). -/
def BookLayoutsValid (b : SemBook) : Prop :=
  ∀ (G : SemGeo) (psel : SemSrc → Nat) (T : Trace), (∀ t ∈ T.tabs, t.1 ∈ b.srcs) →
    (∀ W, execParts T.tabs W ≠ [] → entryVarsOf (execWs T.tabs W) ≤ 32 → Valid (execLay G psel T.tabs W)) ∧
    (∀ A : ArenaGeo, 1 ≤ A.logK → entryVarsOf [A.logK - 1] ≤ 32 → Valid (arenaLay G A psel T)) ∧
    (∀ H : HashGeo, LinksWF b → H.cols.length = 12 → 6 + H.stride + T.spongeLg ≤ H.tv →
      entryVarsOf [T.spongeLg] ≤ 32 → Valid (hashLay G H psel T))

/-- **A book whose ports fit their lanes has valid pointer layouts.** -/
theorem bookLayoutsValid (b : SemBook) (hb : bookFits b = true) : BookLayoutsValid b := by
  intro G psel T hsrc
  refine ⟨fun W hparts hw => ?_, fun A hk hw => ?_, fun H hwf hcols htv hw => ?_⟩
  · exact accepted_valid (execLay_accepted G psel T.tabs W hparts hw fun t ht => (bookFits_ports hb (hsrc t ht)).1)
  · exact accepted_valid (arenaLay_accepted G A psel T hk hw (entry_fits _ _)
      fun t ht => (bookFits_ports hb (hsrc t ht)).2.1)
  · exact accepted_valid (hashLay_accepted G H psel T b hwf hsrc hcols htv hw
      fun t ht => (bookFits_ports hb (hsrc t ht)).2.2)

theorem callBook_fits : bookFits SbpfCallRegions.callBook = true := by kernel_decide

theorem solanaSquaredStep_fits : bookFits SolanaSquared.Book.solanaSquaredStepBook = true := by kernel_decide

/-- The sBPF call book. -/
theorem callBook_layouts : BookLayoutsValid SbpfCallRegions.callBook := bookLayoutsValid _ callBook_fits

/-- The SolanaSquared step book. -/
theorem solanaSquaredStep_layouts : BookLayoutsValid SolanaSquared.Book.solanaSquaredStepBook :=
  bookLayoutsValid _ solanaSquaredStep_fits

#assert_std_axioms chunkWidths_all chunkWidths_spec chunkWidths_none accepted_rowValid accepted_partsValid
  accepted_entryValid accepted_valid tooth_word_outside_lane mkHost_ok execLay_accepted arenaLay_accepted
  hashLay_accepted entry_fits regionFits_of_bound bookLayoutsValid callBook_fits solanaSquaredStep_fits
  callBook_layouts solanaSquaredStep_layouts

end PanZk.Zkvm.HiddenLayoutWf
