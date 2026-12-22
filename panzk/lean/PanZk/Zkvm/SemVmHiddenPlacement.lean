-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenLayoutWf
import PanZk.Zkvm.SemVmHiddenLinkRuns

/-! # `PanZk.Zkvm.SemVmHiddenPlacement` — where a hiding `sem_vm` proof's table holds a trace

The verifiers of the link coprocessors read one committed table of 64-bit words `W`. This module
fixes where that table holds a trace (`Geom`, `Placed`), builds the adjacent and the aligned link's
layouts over it, and shows that every link's verifier reads the trace there.

* `Geom`: the selectors of a proof's segments (regions, entry, arena, sponge, pointer segments,
  companions), what `Layout::lift` appends to a point of the segment.
* `adjHostsOf`, `adjLay`: the hosts and groups `adjacent_co` builds, in its order: adjacent ports
  against the next lane, call ports with no active target against the empty table, table reads
  against their public tables, static groups against their source (`staticSrc`: the region's own
  segment, another's, or the empty table when the source has none).
* `adjLay_wf`: every host reads words of its lanes, for a book whose ports and records fit
  (`staticFits`) and a trace whose fixed target rows are rows of their source (`RowsFit`).
* `alignedLay`, `alignedLay_wf`: the hosts of `aligned_co_mode` in the hiding layout.
* `Placed G W T`: the table `W` holds the trace `T`: each region's lanes (zero past the last), the
  entry, the arena, the sponge's records, the companions, and in each pointer word a value whose
  every one-hot reading is the trace's pointer.
* `placed_exec`, `placed_arena`, `placed_hash` (`PtrHolds`), `placed_adj` (`AdjHolds`),
  `placed_aligned` (`AlignedHolds`): a placed trace is held at the places each verifier reads.
* `tooth_overlap`: two regions on one segment whose first words differ have no table.
-/

namespace PanZk.Zkvm.HiddenPlacement

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (entryVarsOf entryAt placeAlong rustOrder clog2Aux)
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenPointer (PLay PHost TPart PtrHolds tabLink hostWord tgtWord bits_at)
open PanZk.Zkvm.HiddenAligned (AHost APort ALink AlignedHolds hostIdx tgtIdx)
open PanZk.Zkvm.HiddenAdjacent (Geo AdjHost ASrc AdjGroup AdjLink AdjHolds LinkHolds EntryHolds TupHolds laneWord Both)
open PanZk.Zkvm.HiddenLayoutWf

/-- A region with its lanes. -/
abbrev Tab := SemSrc × List (Nat → BitVec 64)

/-! ## 1. Powers of two -/

theorem clog2Aux_le : ∀ (fuel n k : Nat), n ≤ 2 ^ k → clog2Aux fuel n ≤ k
  | 0, _, _, _ => Nat.zero_le _
  | fuel + 1, n, k, h => by
    simp only [clog2Aux]
    split
    · exact Nat.zero_le _
    · cases k with
      | zero => simp at h; omega
      | succ k =>
        have := clog2Aux_le fuel ((n + 1) / 2) k (by rw [Nat.pow_succ] at h; omega)
        omega

/-- `2^n` lanes have `n` lane variables. -/
theorem lg_pow (n : Nat) : lg (2 ^ n) = n :=
  Nat.le_antisymm (clog2Aux_le _ _ _ (Nat.le_refl _))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_two_pow_lg (2 ^ n)))

theorem entryVarsOf_one (n : Nat) : entryVarsOf [n] = max 1 n := by
  show max 1 (lg (2 ^ n + 0)) = _
  rw [Nat.add_zero, lg_pow]

/-! ## 2. The geometry of a proof's table -/

/-- The selectors of the segments of a table of `nv` variables: each region's lanes, the arena and
the entry (`ArenaGeo`), the sponge (`HashGeo`, whose slot and record columns the companions share),
the pointer segments of the exec link of each width, of the arena link and of the hash link, and the
companion of each aligned port of a region (by its index among the region's aligned ports). -/
structure Geom where
  nv : Nat
  sel : SemSrc → Nat
  arena : ArenaGeo
  hash : HashGeo
  execP : Nat → SemSrc → Nat
  arenaP : SemSrc → Nat
  hashP : SemSrc → Nat
  comp : SemSrc → Nat → Nat

def Geom.sem (G : Geom) : SemGeo := ⟨G.nv, G.sel⟩

/-- The geometry of a region's segment. -/
def regGeo (G : Geom) (t : Tab) : Geo := ⟨lg t.2.length, wordVars (compile t.1), G.sel t.1⟩

/-! ## 3. The adjacent link's layout -/

/-- The source of a static group and the words of its record there (`adjacent_co`): the region's
own segment, the segment of the active region it names, or an empty public table. -/
def staticSrc (G : Geom) (b : SemBook) (tabs : List Tab) (t : Tab) (id : Nat) : ASrc × List Nat :=
  if id = t.1.regionId then (.host, (compile t.1).record)
  else match srcTab tabs id with
    | some t' => (.seg (regGeo G t'), (compile t'.1).record)
    | none => (.pub fun _ => List.replicate (bookWidth b id) 0, List.range (bookWidth b id))

theorem staticSrc_own (G : Geom) (b : SemBook) (tabs : List Tab) (t : Tab) {id : Nat} (h : id = t.1.regionId) :
    staticSrc G b tabs t id = (.host, (compile t.1).record) := ite_eq_left h

theorem staticSrc_seg (G : Geom) (b : SemBook) (tabs : List Tab) (t t' : Tab) {id : Nat} (h : id ≠ t.1.regionId)
    (hf : srcTab tabs id = some t') : staticSrc G b tabs t id = (.seg (regGeo G t'), (compile t'.1).record) := by
  unfold staticSrc; rw [ite_eq_right h, hf]

theorem staticSrc_none (G : Geom) (b : SemBook) (tabs : List Tab) (t : Tab) {id : Nat} (h : id ≠ t.1.regionId)
    (hf : srcTab tabs id = none) :
    staticSrc G b tabs t id = (.pub fun _ => List.replicate (bookWidth b id) 0, List.range (bookWidth b id)) := by
  unfold staticSrc; rw [ite_eq_right h, hf]

/-- **The hosts `adjacent_co` builds on region `t`'s segment**, in its order (`regionLinks`). -/
def adjHostsOf (G : Geom) (b : SemBook) (T : Trace) (t : Tab) : List AdjHost :=
  (if (compile t.1).adjPorts.isEmpty then []
    else [⟨(compile t.1).adjPorts, (compile t.1).record, .shift 1, .host, chainOf b t.1⟩]) ++
  ((emptyWidths T t).map (fun W => (⟨(compile t.1).lookupExecPorts.filter fun p => p.vals.length = W,
      List.range W, .row 0, .pub fun _ => List.replicate W 0, false⟩ : AdjHost)) ++
  (((compile t.1).effects.filterMap treadOf).map (fun tp => (⟨[⟨tp.en, none, tp.portVals⟩],
      List.range (2 + tp.vals.length), tp.pos, .pub (tableEntry tp), false⟩ : AdjHost)) ++
   (staticKeys (compile t.1)).map (fun key => (⟨staticGroup (compile t.1) key,
      (staticSrc G b T.tabs t key.1).2, key.2, (staticSrc G b T.tabs t key.1).1, false⟩ : AdjHost))))

/-- The group of region `t`. -/
def adjGroupOf (G : Geom) (b : SemBook) (T : Trace) (t : Tab) : AdjGroup :=
  ⟨regGeo G t, regionPv b T t, adjHostsOf G b T t⟩

/-- **The adjacent link's layout**: a group for each region with a static link. -/
def adjLay (G : Geom) (b : SemBook) (T : Trace) : AdjLink :=
  ⟨G.nv, adjC b T, (T.tabs.filter fun t => !(regionLinks b T t).isEmpty).map (adjGroupOf G b T)⟩

/-- Every word the region's static, table and aligned ports read, and every word of its record, is a
word of its lane. -/
def staticFits (r : CompiledSemRegion) : Bool :=
  portsFit (wordVars r) (r.adjPorts ++ (r.staticPorts ++ (r.tablePorts ++ r.alignedPorts))) &&
    r.record.all fun x => decide (x < 2 ^ wordVars r)

/-- **Every fixed row a static group reads is a lane of its source** (`check`: `r < 1 << slv`). -/
def RowsFit (T : Trace) : Prop :=
  ∀ t ∈ T.tabs, ∀ key ∈ staticKeys (compile t.1), ∀ r, key.2 = .row r →
    ∀ t', srcTab T.tabs key.1 = some t' → r < 2 ^ lg t'.2.length

/-- The tables are of distinct regions. -/
def IdsNodup (tabs : List Tab) : Prop := (tabs.map fun t => t.1.regionId).Nodup

theorem srcTab_own : ∀ {tabs : List Tab}, IdsNodup tabs → ∀ {t : Tab}, t ∈ tabs → srcTab tabs t.1.regionId = some t
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hnd, t, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    unfold srcTab
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : (a.1.regionId == t.1.regionId) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        exact ha (List.mem_map.mpr ⟨t, h, he.symm⟩)
      rw [List.find?_cons, hne]
      exact srcTab_own hl h

theorem portFits_none {wv : Nat} {p : Port} (h : portFits wv p = true) :
    p.en < 2 ^ wv ∧ ∀ w ∈ p.vals, w < 2 ^ wv := by
  unfold portFits at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, fun w hw => of_decide_eq_true (List.all_eq_true.mp h.1.2 w hw)⟩

section Fits

variable {r : CompiledSemRegion} (h : staticFits r = true)
include h

theorem fits_mem {p : Port} (hp : p ∈ r.adjPorts ∨ p ∈ r.staticPorts ∨ p ∈ r.tablePorts ∨ p ∈ r.alignedPorts) :
    p.en < 2 ^ wordVars r ∧ ∀ w ∈ p.vals, w < 2 ^ wordVars r := by
  unfold staticFits at h
  rw [Bool.and_eq_true] at h
  exact portFits_none (List.all_eq_true.mp h.1 p (by simpa only [List.mem_append] using hp))

theorem fits_record : ∀ w ∈ r.record, w < 2 ^ wordVars r := by
  unfold staticFits at h
  rw [Bool.and_eq_true] at h
  exact fun w hw => of_decide_eq_true (List.all_eq_true.mp h.2 w hw)

theorem fits_group {key : Nat × StaticAt} {p : Port} (hp : p ∈ staticGroup r key) :
    p.en < 2 ^ wordVars r ∧ ∀ w ∈ p.vals, w < 2 ^ wordVars r := by
  obtain ⟨e, he, hsp⟩ := mem_staticGroup hp
  refine fits_mem h (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨e, he, ?_⟩)))
  cases e with
  | look lp => simp [staticPortOf] at hsp; simp [Effect.staticPorts, hsp.2]
  | call cp =>
    simp only [staticPortOf] at hsp
    split at hsp
    · simp at hsp
    · rename_i ha
      cases hr : cp.row0 with
      | none => rw [hr] at hsp; simp at hsp
      | some target => rw [hr] at hsp; simp at hsp; simp [Effect.staticPorts, ha, hr, hsp.2]
  | _ => simp [staticPortOf] at hsp

theorem fits_table {tp : TablePort} (hp : tp ∈ r.effects.filterMap treadOf) :
    tp.en < 2 ^ wordVars r ∧ ∀ w ∈ tp.portVals, w < 2 ^ wordVars r := by
  obtain ⟨e, he, het⟩ := List.mem_filterMap.mp hp
  refine fits_mem h (p := ⟨tp.en, none, tp.portVals⟩) (Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨e, he, ?_⟩))))
  cases e <;> simp [treadOf] at het
  subst het; exact List.mem_cons_self

end Fits

theorem record_head (r : CompiledSemRegion) : r.record.headD 0 = wEn := rfl

/-- **The adjacent link's hosts read words of their lanes** (`AdjHost.WF`, what
`AdjacentLinkCo::check` requires), for every trace of regions that fit. -/
theorem adjLay_wf (G : Geom) (b : SemBook) (T : Trace) (hids : IdsNodup T.tabs)
    (hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true ∧ staticFits (compile t.1) = true) (hrows : RowsFit T) :
    ∀ Gr ∈ (adjLay G b T).groups, ∀ h ∈ Gr.hosts, h.WF Gr.g := by
  intro Gr hGr h hh
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hGr
  have ht := (List.mem_filter.mp ht').1
  obtain ⟨hrf, hsf⟩ := hfit t ht
  have hh' : h ∈ adjHostsOf G b T t := hh
  unfold adjHostsOf at hh'
  rcases List.mem_append.mp hh' with hh' | hh'
  · split at hh'
    · exact absurd hh' List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp hh'
      exact ⟨fun q hq => fits_mem hsf (Or.inl hq), ⟨fits_record hsf, fun r hr => by simp at hr⟩,
        fun _ => fits_record hsf _ List.mem_cons_self⟩
  rcases List.mem_append.mp hh' with hh' | hh'
  · obtain ⟨W, _, rfl⟩ := List.mem_map.mp hh'
    refine ⟨fun q hq => portFits_none (List.all_eq_true.mp hrf q ?_), trivial, fun hc => absurd hc Bool.false_ne_true⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hq).1)
  rcases List.mem_append.mp hh' with hh' | hh'
  · obtain ⟨tp, htp, rfl⟩ := List.mem_map.mp hh'
    refine ⟨fun q hq => ?_, trivial, fun hc => absurd hc Bool.false_ne_true⟩
    obtain rfl := List.mem_singleton.mp hq
    exact fits_table hsf htp
  · obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hh'
    refine ⟨fun q hq => fits_group hsf hq, ?_, fun hc => absurd hc Bool.false_ne_true⟩
    dsimp only
    by_cases hid : key.1 = t.1.regionId
    · rw [staticSrc_own G b T.tabs t hid]
      exact ⟨fits_record hsf, fun r hr => hrows t ht key hkey r hr t (by rw [hid]; exact srcTab_own hids ht)⟩
    · cases hfind : srcTab T.tabs key.1 with
      | none => rw [staticSrc_none G b T.tabs t hid hfind]; trivial
      | some t' =>
        rw [staticSrc_seg G b T.tabs t t' hid hfind]
        have ht2 : t' ∈ T.tabs := List.mem_of_find?_eq_some hfind
        exact ⟨fits_record (hfit t' ht2).2, fun r hr => hrows t ht key hkey r hr t' hfind⟩

/-! ## 4. The aligned link's layout -/

/-- The companion of aligned port `p`, the region's `j`-th: `2^m` sponge slots, the record at the
sponge's columns (`companion_part` in the hiding mode). -/
def compPort (G : Geom) (t : Tab) (p : Port) (j : Nat) : APort :=
  ⟨p.vals, 6 + G.hash.stride + lg t.2.length, G.comp t.1 j, 6 + G.hash.stride, G.hash.cols⟩

/-- The checked aligned ports of a region (`companions`: a permutation port has no companion). -/
def compPorts (G : Geom) (t : Tab) : List APort :=
  ((compile t.1).alignedPorts.zipIdx.filter fun pj => decide (¬ isPerm pj.1)).map fun pj => compPort G t pj.1 pj.2

def alignedHost (G : Geom) (t : Tab) : AHost :=
  ⟨lg t.2.length, wordVars (compile t.1), G.sel t.1, compPorts G t⟩

/-- **The aligned link's layout** (`aligned_co_mode`): a host for each region with a companion. -/
def alignedLay (G : Geom) (T : Trace) : ALink :=
  ⟨G.nv, (T.tabs.filter fun t => !(compPorts G t).isEmpty).map (alignedHost G)⟩

/-- **The aligned link's layout is well formed**, for every trace. -/
theorem alignedLay_wf (G : Geom) (T : Trace) : (alignedLay G T).WF := by
  intro h hh p hp
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hh
  obtain ⟨pj, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨Nat.le_add_right 6 _, Nat.le_refl _⟩

/-! ## 5. What a pointer word says -/

/-- The word `x` of a pointer segment, read as the one-hot chunks of the layout's widths, names no
entry but `e`. A word that is not one-hot in some chunk names none: the row checks refuse it. -/
def Names (L : PLay) (x e : Nat) : Prop :=
  ∀ σ, σ < 2 ^ L.w → (∀ i, i < L.d → ∀ v, v < 2 ^ L.wd i →
    x.testBit (L.off i + v) = decide (v = σ / 2 ^ L.sh i % 2 ^ L.wd i)) → σ = e

/-- The word of the pointer of port `p` of lane `u` of host `k`. -/
def ptrWord (L : PLay) (k p u : Nat) : Nat := hostWord L.nv (L.host k).ap 0 (p + 2 ^ (L.host k).pv * u)

/-- Every pointer word of the link's real rows names the trace's pointer. -/
def PtrPlaced (L : PLay) (W : Nat → Nat) (Lk : Link) : Prop :=
  ∀ k (hk : k < Lk.hosts.length) p, p < Lk.hosts[k].ports.length → ∀ u, u < Lk.hosts[k].lanes.length →
    Names L (W (ptrWord L k p u)) (Lk.ptr k p u)

/-- The entry's segment. -/
def entryHost (G : Geom) (T : Trace) : AHost :=
  ⟨0, lg (entryCircuit T.rootMode T.obl).numWords, G.arena.esel, []⟩

/-- The arena's and the sponge's segments as target parts. -/
def arenaPart (G : Geom) : APort := ⟨[], 6 + G.arena.logK, G.arena.sel, 7, [0, 64]⟩
def spongePart (G : Geom) : APort := ⟨[], G.hash.tv, G.hash.sel, 6 + G.hash.stride, G.hash.cols⟩

/-- **The committed table `W` holds the trace `T`** in the geometry `G`. -/
structure Placed (G : Geom) (W : Nat → Nat) (T : Trace) : Prop where
  /-- Word `w` of lane `u` of each region's segment, zero past the region's lanes. -/
  lane : ∀ t ∈ T.tabs, ∀ u, u < 2 ^ lg t.2.length → ∀ w, w < 2 ^ wordVars (compile t.1) →
    W (hostWord G.nv (regGeo G t).ah w u) = (laneWord t u w).toNat
  entry : (arenaLink T).hosts ≠ [] → ∀ w, w < 2 ^ lg (entryCircuit T.rootMode T.obl).numWords →
    W (hostWord G.nv (entryHost G T) w 0) = (T.entry w).toNat
  arenaLen : (arenaLink T).hosts ≠ [] → T.arena.length ≤ 2 ^ (G.arena.logK - 1)
  arena : (arenaLink T).hosts ≠ [] → ∀ j, j < 2 ^ (G.arena.logK - 1) →
    W (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 0 j) = (T.arena.getD j (0#64, 0#64)).1.toNat ∧
    W (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 1 j) = (T.arena.getD j (0#64, 0#64)).2.toNat
  sponge : (hashLink T).hosts ≠ [] → ∀ j, j < 2 ^ T.spongeLg → ∀ c, c < 12 →
    W (tgtWord G.nv T.spongeLg (spongePart G) c j) = (T.sponge j c).toNat
  /-- The companion of each checked aligned port, at the port's first index among the region's. -/
  comp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → ∀ u, u < t.2.length →
    ∀ c, c < p.vals.length →
      W (tgtWord G.nv (lg t.2.length) (compPort G t p ((compile t.1).alignedPorts.idxOf p)) c u)
        = (T.comp t.1 p u c).toNat
  execPtr : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] →
    PtrPlaced (execLay G.sem (G.execP W') T.tabs W') W (execLink T W')
  arenaPtr : (arenaLink T).hosts ≠ [] → PtrPlaced (arenaLay G.sem G.arena G.arenaP T) W (arenaLink T)
  hashPtr : (hashLink T).hosts ≠ [] → PtrPlaced (hashLay G.sem G.hash G.hashP T) W (hashLink T)

/-! ## 6. Word addresses -/

/-- A record's column at word `r` of a slot of `2^k` words is that word of the lane. -/
theorem tgtWord_slot (nv m k sel : Nat) (ws cols : List Nat) (c u r : Nat) (hc : cols.getD c 0 = 64 * r)
    (hr : r < 2 ^ k) (tv : Nat) (htv : tv = 6 + k + m) :
    tgtWord nv m ⟨ws, tv, sel, 6 + k, cols⟩ c u = hostWord nv ⟨m, k, sel, []⟩ r u := by
  subst htv
  have h64 : (2 : Nat) ^ (6 + k) = 64 * 2 ^ k := by rw [Nat.pow_add]
  have h1 : 64 * r < 2 ^ (6 + k) := by rw [h64]; exact Nat.mul_lt_mul_of_pos_left hr (by decide)
  have h2 : 64 * r / 2 ^ (6 + k + m) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  unfold tgtWord hostWord AHost.stride
  dsimp only
  rw [hc, Nat.mod_eq_of_lt h1, h2, Nat.mul_div_cancel_left _ (by decide : 0 < 64), show 6 + k - 6 = k by omega,
    show 6 + k + m - (6 + k) - m = 0 by omega, Nat.zero_mod, Nat.pow_zero, Nat.one_mul, Nat.zero_add]

/-- The bit `b` of word `w` of lane `u`, at the index the adjacent link's program reads. -/
theorem idx_eq (nv : Nat) (g : Geo) {w : Nat} (hw : w < 2 ^ g.wv) (u b : Nat) :
    Geo.idx nv g u (b + 64 * w) = b + 2 ^ 6 * hostWord nv g.ah w u := by
  unfold Geo.idx hostWord AHost.stride Geo.ah Geo.stride
  dsimp only
  rw [Nat.mod_eq_of_lt hw, Nat.pow_add]
  generalize u + 2 ^ g.m * (g.sel % 2 ^ (nv - (6 + g.wv + g.m))) = K
  rw [show (2 : Nat) ^ 6 = 64 by decide, Nat.mul_assoc]
  omega

section Held

variable {R : Type} [LawfulField R] {G : Geom} {W : Nat → Nat} {T : Trace}

theorem lane_bit (h : Placed G W T) {t : Tab} (ht : t ∈ T.tabs) {u w b : Nat} (hu : u < 2 ^ lg t.2.length)
    (hw : w < 2 ^ wordVars (compile t.1)) (hb : b < 64) :
    (PointerLink.One.bits W (Geo.idx G.nv (regGeo G t) u (b + 64 * w)) : R) = bitVal ((laneWord t u w).getLsbD b) := by
  rw [idx_eq G.nv (regGeo G t) hw, bits_at W b _ hb, h.lane t ht u hu w hw]
  rfl

/-- Word `c` of record `j` of a table is the record's word in lane `j`, zero past the lanes. -/
theorem tabRec_getD (t : Tab) (C j c : Nat) (hc : c < (compile t.1).record.length) :
    (tabRec C t j).getD c 0 = (laneWord t j ((compile t.1).record.getD c 0)).toNat := by
  unfold tabRec laneWord
  cases t.2[j]? with
  | none =>
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | some w =>
    dsimp only
    unfold recWords
    simp [List.getD_eq_getElem?_getD, hc]

theorem tabRec_length (t : Tab) (C j : Nat) (hC : (compile t.1).record.length = C) : (tabRec C t j).length = C :=
  (tabRec_wf C t j fun _ => hC).1

/-- The table holds record `j` of a region at the region's lanes. -/
theorem tup_held (h : Placed G W T) (hfit : ∀ t ∈ T.tabs, staticFits (compile t.1) = true) {t : Tab}
    (ht : t ∈ T.tabs) {j C : Nat} (hj : j < 2 ^ lg t.2.length) (hC : (compile t.1).record.length = C) :
    TupHolds (R := R) (PointerLink.One.bits W) G.nv (regGeo G t) j (compile t.1).record (tabRec C t j) := by
  refine ⟨by rw [tabRec_length t C j hC, hC], fun c hc b hb => ?_⟩
  have hw : (compile t.1).record.getD c 0 < 2 ^ wordVars (compile t.1) :=
    fits_record (hfit t ht) _ (by simp [List.getD_eq_getElem?_getD, hc])
  rw [lane_bit h ht hj hw hb, tabRec_getD t C j c hc]
  rfl

theorem tabRec_past (t : Tab) (C j : Nat) (hj : 2 ^ lg t.2.length ≤ j) : ∀ x ∈ tabRec C t j, x = 0 := by
  have : t.2[j]? = none := List.getElem?_eq_none (Nat.le_trans (le_two_pow_lg _) hj)
  unfold tabRec
  rw [this]
  exact fun x hx => List.eq_of_mem_replicate hx

/-! ## 7. The adjacent link's hosts are held -/

theorem both_append {α β : Type} {r : α → β → Prop} : ∀ {a a' : List α} {c c' : List β}, Both r a c → Both r a' c' →
    Both r (a ++ a') (c ++ c')
  | [], _, [], _, .nil, h' => h'
  | _ :: _, _, _ :: _, _, .cons h hs, h' => .cons h (both_append hs h')

theorem both_maps {α β γ : Type} {r : α → β → Prop} (f : γ → α) (g : γ → β) :
    ∀ l : List γ, (∀ x ∈ l, r (f x) (g x)) → Both r (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x List.mem_cons_self) (both_maps f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A static link is held when its ports fit the lane and the table holds the entries it names. -/
theorem linkHolds_mk (h : Placed G W T) {t : Tab} (ht : t ∈ T.tabs) (rec : List Nat) (tgt : StaticAt) (src : ASrc)
    (c : Bool) (ports : List Port) (C : Nat) (σ : Nat → Nat) (entry : Nat → List Nat)
    (hfit : ∀ q ∈ ports, q.en < 2 ^ wordVars (compile t.1) ∧ ∀ w ∈ q.vals, w < 2 ^ wordVars (compile t.1))
    (hent : ∀ u, u < 2 ^ lg t.2.length → EntryHolds (R := R) (PointerLink.One.bits W) G.nv (regGeo G t)
      ⟨ports, rec, tgt, src, c⟩ u (entry (σ u)))
    (hc : c = true → rec.headD 0 = wEn ∧ wEn < 2 ^ wordVars (compile t.1)) :
    LinkHolds (R := R) (PointerLink.One.bits W) G.nv (regGeo G t) t ⟨ports, rec, tgt, src, c⟩
      (Link.static ⟨t.2, ports⟩ C σ entry, c) := by
  refine ⟨rfl, rfl, fun u hu q hq w hw b hb => ?_, hent, fun hc' => ⟨(hc hc').1, fun v hv => ?_⟩⟩
  · refine lane_bit h ht hu ?_ hb
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hfit q hq).1
    · exact (hfit q hq).2 w hw
  · have := lane_bit (R := R) h ht hv (hc hc').2 (b := 0) (by decide)
    rwa [Nat.zero_add] at this

/-- **`AdjHolds`: the table holds every static link of a placed trace** at the places the adjacent
link's layout reads. -/
theorem placed_adj [DecidableEq R] (h : Placed G W T) (b : SemBook) (hids : IdsNodup T.tabs) (hbook : LinksWF b)
    (hsrc : ∀ t ∈ T.tabs, t.1 ∈ b.srcs)
    (hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true ∧ staticFits (compile t.1) = true) :
    AdjHolds (R := R) (adjLay G b T) (PointerLink.One.bits W) b T := by
  intro t ht _ hne
  have hmem : adjGroupOf G b T t ∈ (adjLay G b T).groups :=
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simpa using hne⟩, rfl⟩
  obtain ⟨gi, hgi, he⟩ := List.getElem_of_mem hmem
  refine ⟨gi, hgi, ?_⟩
  rw [he]
  refine ⟨rfl, rfl, rfl, ?_⟩
  obtain ⟨hrf, hsf⟩ := hfit t ht
  have hfs : ∀ t ∈ T.tabs, staticFits (compile t.1) = true := fun t ht => (hfit t ht).2
  have hEn : wEn < 2 ^ wordVars (compile t.1) := fits_record hsf _ List.mem_cons_self
  show Both _ (adjHostsOf G b T t) (regionLinks b T t)
  unfold adjHostsOf regionLinks
  refine both_append ?_ (both_append (both_maps _ _ _ fun W' _ => ?_) (both_append
    (both_maps _ _ _ fun tp htp => ?_) (both_maps _ _ _ fun key hkey => ?_)))
  · split
    · exact .nil
    · refine .cons (linkHolds_mk h ht _ _ _ _ _ _ _ _ (fun q hq => fits_mem hsf (Or.inl hq)) (fun u hu => ?_)
        (fun _ => ⟨rfl, hEn⟩)) .nil
      exact ⟨fun hj => tup_held h hfs ht hj rfl, fun hj => tabRec_past t _ _ hj⟩
  · refine linkHolds_mk h ht _ _ _ _ _ _ _ _ (fun q hq => portFits_none (List.all_eq_true.mp hrf q ?_))
      (fun u hu => rfl) (fun hc => absurd hc Bool.false_ne_true)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hq).1)
  · refine linkHolds_mk h ht _ _ _ _ _ _ _ _ (fun q hq => ?_) (fun u hu => rfl) (fun hc => absurd hc Bool.false_ne_true)
    obtain rfl := List.mem_singleton.mp hq
    exact fits_table hsf htp
  · refine linkHolds_mk h ht _ _ _ _ _ _ _ _ (fun q hq => fits_group hsf hq) (fun u hu => ?_)
      (fun hc => absurd hc Bool.false_ne_true)
    have hwid : ∀ t' ∈ T.tabs, t'.1.regionId = key.1 → (compile t'.1).record.length = bookWidth b key.1 := by
      intro t' ht' hid
      obtain ⟨e, he, hek⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hkey)
      obtain ⟨kp, hkp, hkk⟩ := Option.map_eq_some_iff.mp hek
      obtain ⟨hex, hall⟩ := (hbook t.1 (hsrc t ht)).2.2.2 e he kp hkp
      rw [hkk] at hex hall
      rw [bookWidth_eq hex hall]
      exact hall _ (hsrc t' ht') hid
    show EntryHolds (R := R) _ _ _ ⟨_, (staticSrc G b T.tabs t key.1).2, key.2, (staticSrc G b T.tabs t key.1).1, false⟩ u
      (staticEntry T.tabs (bookWidth b key.1) key.1 (key.2.rowOf u))
    unfold staticEntry
    by_cases hid : key.1 = t.1.regionId
    · rw [staticSrc_own G b T.tabs t hid, show srcTab T.tabs key.1 = some t by rw [hid]; exact srcTab_own hids ht]
      exact ⟨fun hj => tup_held h hfs ht hj (hwid t ht hid.symm), fun hj => tabRec_past t _ _ hj⟩
    · cases hfind : srcTab T.tabs key.1 with
      | none => rw [staticSrc_none G b T.tabs t hid hfind]; exact rfl
      | some t' =>
        rw [staticSrc_seg G b T.tabs t t' hid hfind]
        have ht2 : t' ∈ T.tabs := List.mem_of_find?_eq_some hfind
        have hid' : t'.1.regionId = key.1 := eq_of_beq (List.find?_some (p := fun t : Tab => t.1.regionId == key.1) hfind)
        exact ⟨fun hj => tup_held h hfs ht2 hj (hwid t' ht2 hid'), fun hj => tabRec_past t' _ _ hj⟩

/-! ## 8. The aligned link's hosts are held -/

/-- **`AlignedHolds`: the table holds every checked aligned port of a placed trace** and its
companion at the places the aligned link's layout reads. -/
theorem placed_aligned [DecidableEq R] (h : Placed G W T) (hfit : ∀ t ∈ T.tabs, staticFits (compile t.1) = true) :
    AlignedHolds (R := R) (alignedLay G T) (PointerLink.One.bits W) T := by
  intro t ht p hp hperm
  let j := (compile t.1).alignedPorts.idxOf p
  have hpj : compPort G t p j ∈ compPorts G t := by
    refine List.mem_map.mpr ⟨(p, j), List.mem_filter.mpr ⟨?_, by simpa using hperm⟩, rfl⟩
    rw [List.mk_mem_zipIdx_iff_getElem?]
    have hj : j < (compile t.1).alignedPorts.length := List.idxOf_lt_length_of_mem hp
    rw [List.getElem?_eq_getElem hj]
    exact congrArg some (List.getElem_idxOf hj)
  have hmem : alignedHost G t ∈ (alignedLay G T).hosts :=
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simpa using List.ne_nil_of_mem hpj⟩, rfl⟩
  obtain ⟨g, hg, hge⟩ := List.getElem_of_mem hmem
  refine ⟨g, hg, ?_⟩
  rw [hge]
  obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem (show compPort G t p j ∈ (alignedHost G t).ports from hpj)
  refine ⟨q, hq, ?_⟩
  rw [hqe]
  refine ⟨rfl, le_two_pow_lg _, fun c hc u hu b hb => ⟨?_, ?_⟩⟩
  · have hw : p.vals.getD c 0 < 2 ^ wordVars (compile t.1) :=
      (fits_mem (hfit t ht) (Or.inr (Or.inr (Or.inr hp)))).2 _ (by simp [List.getD_eq_getElem?_getD, hc])
    show (PointerLink.One.bits W (b + 2 ^ 6 * hostWord G.nv (regGeo G t).ah (p.vals.getD c 0) u) : R) = _
    rw [bits_at W b _ hb, h.lane t ht u (Nat.lt_of_lt_of_le hu (le_two_pow_lg _)) _ hw]
    unfold laneWord
    rw [List.getElem?_eq_getElem hu]
    rfl
  · show (PointerLink.One.bits W (b + 2 ^ 6 * tgtWord G.nv (lg t.2.length) (compPort G t p j) c u) : R) = _
    rw [bits_at W b _ hb, h.comp t ht p hp hperm u hu c hc]
    rfl

/-! ## 9. The pointer links are held -/

/-- A host of a pointer link in both forms: its lanes and ports, and where they are. -/
structure HSpec where
  lanes : List (Nat → BitVec 64)
  m : Nat
  wv : Nat
  sel : Nat
  psel : Nat
  ports : List Port

namespace HSpec
def keep (s : HSpec) : Bool := !s.ports.isEmpty
def ph (s : HSpec) : PHost := ⟨s.m, 6 + s.wv, s.sel, s.psel, lg s.ports.length, s.ports.map portRow⟩
def lh (s : HSpec) : Host := ⟨s.lanes, s.ports⟩
def pho (s : HSpec) : Option PHost := mkHost s.m s.wv s.sel s.psel s.ports
def lho (s : HSpec) : Option Host := hostOf s.lanes s.ports

/-- The table holds the host's lanes, and its ports read words of them. -/
structure Held (nv : Nat) (W : Nat → Nat) (s : HSpec) : Prop where
  lanes : s.lanes.length ≤ 2 ^ s.m
  fits : portsFit s.wv s.ports = true
  word : ∀ u (hu : u < s.lanes.length) w, w < 2 ^ s.wv → W (hostWord nv ⟨s.m, s.wv, s.sel, []⟩ w u) = (s.lanes[u] w).toNat
end HSpec

theorem pho_map : ∀ l : List HSpec, l.filterMap HSpec.pho = (l.filter HSpec.keep).map HSpec.ph
  | [] => rfl
  | ⟨_, _, _, _, _, []⟩ :: l => pho_map l
  | ⟨_, _, _, _, _, _ :: _⟩ :: l => congrArg (_ :: ·) (pho_map l)

theorem lho_map : ∀ l : List HSpec, l.filterMap HSpec.lho = (l.filter HSpec.keep).map HSpec.lh
  | [] => rfl
  | ⟨_, _, _, _, _, []⟩ :: l => lho_map l
  | ⟨_, _, _, _, _, _ :: _⟩ :: l => congrArg (_ :: ·) (lho_map l)

theorem bitVal_inj {a c : Bool} (h : (bitVal a : R) = bitVal c) : a = c := by
  have h01 := LawfulIntegralDomain.zero_ne_one (R := R)
  cases a <;> cases c <;> first | rfl | exact absurd h h01 | exact absurd h.symm h01

/-- **A pointer link is held** when its hosts are held, its pointer words name the link's pointers
and the table's entries are the link's. -/
theorem ptrHolds_specs (PL : PLay) (Lk : Link) (l : List HSpec) (hP : PL.hosts = l.filterMap HSpec.pho)
    (hL : Lk.hosts = l.filterMap HSpec.lho) (hC : PL.C = Lk.C) (held : ∀ s ∈ l, s.Held PL.nv W)
    (hptr : PtrPlaced PL W Lk) (hent : ∀ j, j < 2 ^ PL.w → (tabLink (R := R) PL W).entry j = Lk.entry j) :
    PtrHolds (R := R) PL W Lk := by
  rw [pho_map] at hP
  rw [lho_map] at hL
  obtain ⟨sv, hsv⟩ : ∃ sv, sv = l.filter HSpec.keep := ⟨_, rfl⟩
  rw [← hsv] at hP hL
  have hheld : ∀ s ∈ sv, s.Held PL.nv W := fun s hs => held s (List.mem_filter.mp (hsv ▸ hs)).1
  obtain ⟨LH, LC, Le, Lp⟩ := Lk
  dsimp only at hL hC hent
  subst hL
  have hk' : ∀ {k}, k < (sv.map HSpec.lh).length → k < sv.length := fun h => by simpa using h
  have host : ∀ k (hk : k < sv.length), PL.host k = (sv[k]).ph := fun k hk => by
    unfold PLay.host; rw [hP]; simp [List.getD_eq_getElem?_getD, hk]
  have hrow : ∀ (s : HSpec) (p : Nat) (hp : p < s.ports.length), s.ph.enW p = s.ports[p].en ∧
      s.ph.coW p = s.ports[p].vals ++ s.ports[p].addr.toList := fun s p hp => by
    unfold PHost.enW PHost.coW HSpec.ph
    simp [List.getD_eq_getElem?_getD, hp, portRow]
  have hah : ∀ s : HSpec, s.ph.ah = ⟨s.m, s.wv, s.sel, []⟩ := fun s => by
    unfold PHost.ah HSpec.ph
    simp only [show 6 + s.wv - 6 = s.wv by omega]
  have hwfit : ∀ s ∈ sv, ∀ p (hp : p < s.ports.length), portFits s.wv s.ports[p] = true := fun s hs p hp =>
    List.all_eq_true.mp (hheld s hs).fits _ (List.getElem_mem hp)
  have hrows : ∀ k (hk : k < sv.length) (H : Host), H = (sv[k]).lh → ∀ p (hp : p < H.ports.length) u
      (hu : u < H.lanes.length), (tabLink (R := R) PL W).en k p u = bitVal ((H.lanes[u] H.ports[p].en).getLsbD 0) ∧
        (tabLink (R := R) PL W).port k p u = portWords H.ports[p] H.lanes[u] := by
    rintro k hk _ rfl p hp u hu
    have hs := List.getElem_mem hk
    generalize hse : sv[k] = s at hp hu hs ⊢
    have hp' : p < s.ports.length := hp
    have hf := portRow_fits (hwfit _ hs p hp')
    have hf1 : s.ports[p].en < 2 ^ s.wv := hf.1
    have hf2 : ∀ x ∈ s.ports[p].vals ++ s.ports[p].addr.toList, x < 2 ^ s.wv := hf.2
    have hw := (hheld _ hs).word u hu
    constructor
    · show bitVal ((W (hostWord PL.nv (PL.host k).ah ((PL.host k).enW p) u)).testBit 0) = _
      rw [host k hk, hse, hah, (hrow s p hp').1, hw _ hf1]
      rfl
    · show ((PL.host k).coW p).map (fun q => W (hostWord PL.nv (PL.host k).ah q u)) = _
      rw [host k hk, hse, hah, (hrow s p hp').2, List.map_congr_left fun q hq => hw q (hf2 q hq)]
      show _ = portWords s.ports[p] s.lanes[u]
      unfold portWords
      cases s.ports[p].addr <;> simp
  refine ⟨?_, hC, fun k hk => ?_, fun k hk => ?_, fun k hk p hp u hu => ?_, fun k hk p hp u hu => ?_,
    fun k hk p hp u hu σ hσ hd => ?_, hent⟩
  · unfold PLay.K; rw [hP]; simp
  · rw [host k (hk' hk)]; simp [PHost.P, HSpec.ph, HSpec.lh]
  · rw [host k (hk' hk)]
    simpa [HSpec.lh, HSpec.ph] using (hheld _ (List.getElem_mem (hk' hk))).lanes
  · exact hrows k (hk' hk) _ (List.getElem_map _) p hp u hu |>.1
  · exact hrows k (hk' hk) _ (List.getElem_map _) p hp u hu |>.2
  · refine hptr k hk p hp u hu σ hσ fun i hi v hv => ?_
    exact bitVal_inj (R := R) (hd i hi v hv)

/-- Entries agree when the parts' records do. -/
theorem entryAt_congr (ws : List Nat) (r1 r2 : Nat → Nat → List Nat) (C : Nat) (pl : List (Nat × Nat)) (j : Nat)
    (h : ∀ k f, (k, f) ∈ pl → ∀ u, u < 2 ^ ws.getD k 0 → r1 k u = r2 k u) :
    entryAt ws r1 C pl j = entryAt ws r2 C pl j := by
  unfold entryAt
  cases hf : pl.find? (fun kf => decide (kf.2 ≤ j ∧ j < kf.2 + 2 ^ ws.getD kf.1 0)) with
  | none => rfl
  | some kf =>
    obtain ⟨k, f⟩ := kf
    have hd := of_decide_eq_true (List.find?_some (p := fun kf : Nat × Nat => decide (kf.2 ≤ j ∧ j < kf.2 + 2 ^ ws.getD kf.1 0)) hf)
    exact h k f (List.mem_of_find?_eq_some hf) (j - f) (by dsimp only at hd; omega)

/-- A region's host of a pointer link. -/
def tabSpec (G : Geom) (psel : SemSrc → Nat) (ports : CompiledSemRegion → List Port) (t : Tab) : HSpec :=
  ⟨t.2, lg t.2.length, wordVars (compile t.1), G.sel t.1, psel t.1, ports (compile t.1)⟩

theorem tabSpec_held (h : Placed G W T) (psel : SemSrc → Nat) (ports : CompiledSemRegion → List Port) {t : Tab}
    (ht : t ∈ T.tabs) (hfit : portsFit (wordVars (compile t.1)) (ports (compile t.1)) = true) :
    (tabSpec G psel ports t).Held G.nv W := by
  refine ⟨le_two_pow_lg _, hfit, fun u hu w hw => ?_⟩
  refine (h.lane t ht u (Nat.lt_of_lt_of_le hu (le_two_pow_lg _)) w hw).trans ?_
  unfold laneWord
  rw [List.getElem?_eq_getElem (show u < t.2.length from hu)]
  rfl

/-- The hosts of the exec link of width `W'`, of the arena link and of the hash link. -/
def execSpecs (G : Geom) (T : Trace) (W' : Nat) : List HSpec :=
  T.tabs.map (tabSpec G (G.execP W') fun r => r.lookupExecPorts.filter fun p => p.vals.length = W')

def arenaSpecs (G : Geom) (T : Trace) : List HSpec :=
  ⟨[T.entry], 0, lg (entryCircuit T.rootMode T.obl).numWords, G.arena.esel, G.arena.epsel,
    entryArenaPorts T.rootMode T.obl⟩ :: T.tabs.map (tabSpec G G.arenaP (·.arenaPorts))

def hashSpecs (G : Geom) (T : Trace) : List HSpec := T.tabs.map (tabSpec G G.hashP (·.lookupHashPorts))

theorem execSpecs_hosts (G : Geom) (T : Trace) (W' : Nat) :
    (execLay G.sem (G.execP W') T.tabs W').hosts = (execSpecs G T W').filterMap HSpec.pho ∧
      (execLink T W').hosts = (execSpecs G T W').filterMap HSpec.lho := by
  unfold execSpecs
  refine ⟨by rw [List.filterMap_map]; rfl, ?_⟩
  show (T.tabs.map _).filterMap _ = _
  rw [List.filterMap_map, List.filterMap_map]; rfl

theorem arenaSpecs_hosts (G : Geom) (T : Trace) :
    (arenaLay G.sem G.arena G.arenaP T).hosts = (arenaSpecs G T).filterMap HSpec.pho ∧
      (arenaLink T).hosts = (arenaSpecs G T).filterMap HSpec.lho := by
  unfold arenaSpecs
  constructor
  · show Option.toList _ ++ _ = _
    rw [List.filterMap_cons, List.filterMap_map]
    unfold HSpec.pho
    dsimp only
    cases mkHost 0 (lg (entryCircuit T.rootMode T.obl).numWords) G.arena.esel G.arena.epsel
      (entryArenaPorts T.rootMode T.obl) <;> rfl
  · show arenaHosts T = _
    unfold arenaHosts
    rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_map, List.filterMap_map]; rfl

theorem hashSpecs_hosts (G : Geom) (T : Trace) :
    (hashLay G.sem G.hash G.hashP T).hosts = (hashSpecs G T).filterMap HSpec.pho ∧
      (hashLink T).hosts = (hashSpecs G T).filterMap HSpec.lho := by
  unfold hashSpecs
  refine ⟨by rw [List.filterMap_map]; rfl, ?_⟩
  show (T.tabs.map _).filterMap _ = _
  rw [List.filterMap_map, List.filterMap_map]; rfl

theorem portsFit_append {wv : Nat} {a c : List Port} (h : portsFit wv (a ++ c) = true) :
    portsFit wv a = true ∧ portsFit wv c = true := by
  unfold portsFit at h ⊢
  rwa [List.all_append, Bool.and_eq_true] at h

theorem regionFits_parts {r : CompiledSemRegion} (h : regionFits r = true) :
    portsFit (wordVars r) r.lookupExecPorts = true ∧ portsFit (wordVars r) r.arenaPorts = true ∧
      portsFit (wordVars r) r.lookupHashPorts = true := by
  obtain ⟨h1, h2⟩ := portsFit_append h
  obtain ⟨h3, h4⟩ := portsFit_append h1
  exact ⟨h3, h4, h2⟩

/-- **`PtrHolds` of the exec link of a width some active region's records have.** -/
theorem placed_exec (h : Placed G W T)
    (hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true ∧ staticFits (compile t.1) = true) (W' : Nat)
    (hhosts : (execLink T W').hosts ≠ []) (hparts : execParts T.tabs W' ≠ []) :
    PtrHolds (R := R) (execLay G.sem (G.execP W') T.tabs W') W (execLink T W') := by
  let ports : CompiledSemRegion → List Port := fun r => r.lookupExecPorts.filter fun p => p.vals.length = W'
  have hCn := execLay_C G.sem (G.execP W') T.tabs W' hparts
  have hnc : (execLay G.sem (G.execP W') T.tabs W').nc = W' := by
    have : (execLay G.sem (G.execP W') T.tabs W').nc + 0 = W' := hCn
    rwa [Nat.add_zero] at this
  refine ptrHolds_specs _ _ (execSpecs G T W') (execSpecs_hosts G T W').1 (execSpecs_hosts G T W').2 hCn (fun s hs => ?_)
    (h.execPtr W' hhosts hparts) (fun j _ => ?_)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    refine tabSpec_held h _ ports ht (List.all_eq_true.mpr fun p hp => ?_)
    exact List.all_eq_true.mp (regionFits_parts (hfit t ht).1).1 p (List.mem_filter.mp hp).1
  · show entryAt (execLay G.sem (G.execP W') T.tabs W').pws _ _ (execLay G.sem (G.execP W') T.tabs W').place j ++ [] = _
    unfold PLay.place
    rw [List.append_nil, execLay_pws, hnc]
    show _ = execEntry T.tabs W' j
    unfold execEntry
    refine entryAt_congr _ _ _ _ _ _ fun k f hkf u hu => ?_
    have hk : k < (execParts T.tabs W').length := by
      have := (PointerLink.rust_order_mem _ k).mp (PointerLink.placeAlong_keys _ _ _ _ _ hkf)
      simpa [execWs] using this
    obtain ⟨t, hte⟩ : ∃ t, t = (execParts T.tabs W')[k] := ⟨_, rfl⟩
    have htp : t ∈ execParts T.tabs W' := hte ▸ List.getElem_mem hk
    have ht : t ∈ T.tabs := (List.mem_filter.mp htp).1
    have hrec : (compile t.1).record.length = W' := of_decide_eq_true (List.mem_filter.mp htp).2
    have hpart : (execLay G.sem (G.execP W') T.tabs W').part k = execPart G.sem t := by
      show ((execParts T.tabs W').map (execPart G.sem)).getD k _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, ← hte]; rfl
    have hu' : u < 2 ^ lg t.2.length := by
      have : (execWs T.tabs W').getD k 0 = lg t.2.length := by
        unfold execWs
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, ← hte]; rfl
      rwa [this] at hu
    have hR : execRec T.tabs W' k u = tabRec W' t u := by
      unfold execRec; rw [List.getElem?_eq_getElem hk, ← hte]
    rw [hR, hpart]
    refine List.ext_getElem (by rw [tabRec_length t W' u hrec]; simp) fun c h1 h2 => ?_
    have hc : c < (compile t.1).record.length := by rw [hrec]; simpa using h1
    have hfw : (compile t.1).record.getD c 0 < 2 ^ wordVars (compile t.1) :=
      fits_record (hfit t ht).2 _ (by simp [List.getD_eq_getElem?_getD, hc])
    have hcol : ((compile t.1).record.map (64 * ·)).getD c 0 = 64 * (compile t.1).record.getD c 0 := by
      simp [List.getD_eq_getElem?_getD, hc]
    have e1 : (tabRec W' t u)[c] = (tabRec W' t u).getD c 0 := by simp [List.getD_eq_getElem?_getD, h2]
    rw [e1, tabRec_getD t W' u c hc, List.getElem_map, List.getElem_range]
    show W (tgtWord G.nv (lg t.2.length) ⟨[], _, G.sel t.1, 6 + wordVars (compile t.1), _⟩ c u) = _
    exact (congrArg W (tgtWord_slot G.nv _ _ _ [] _ c u _ hcol hfw _ rfl)).trans (h.lane t ht u hu' _ hfw)

/-- The one part of a target: its record inside it, zeros past it. -/
theorem entryAt_one (n : Nat) (r : Nat → Nat → List Nat) (C j : Nat) :
    entryAt [n] r C (placeAlong [n] (rustOrder [n]) 0) j = if j < 2 ^ n then r 0 j else List.replicate C 0 := by
  have hp : placeAlong [n] (rustOrder [n]) 0 = [(0, 0)] := rfl
  rw [hp]
  unfold entryAt
  by_cases hj : j < 2 ^ n
  · simp [hj]
  · simp [hj]

theorem chunk_sum {n : Nat} (hn : entryVarsOf [n] ≤ 32) : (chunkWidths (entryVarsOf [n])).sum = max 1 n := by
  rw [(chunkWidths_spec _ (one_le_entryVarsOf _) hn).1, entryVarsOf_one]

/-- **`PtrHolds` of the arena link.** -/
theorem placed_arena (h : Placed G W T) (hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true)
    (hhosts : (arenaLink T).hosts ≠ []) (hw : entryVarsOf [G.arena.logK - 1] ≤ 32) :
    PtrHolds (R := R) (arenaLay G.sem G.arena G.arenaP T) W (arenaLink T) := by
  refine ptrHolds_specs _ _ (arenaSpecs G T) (arenaSpecs_hosts G T).1 (arenaSpecs_hosts G T).2 rfl (fun s hs => ?_)
    (h.arenaPtr hhosts) (fun j hj => ?_)
  · rcases List.mem_cons.mp hs with rfl | hs
    · refine ⟨Nat.le_refl 1, entry_fits _ _, fun u hu w hw => ?_⟩
      obtain rfl : u = 0 := by have : u < 1 := hu; omega
      exact h.entry hhosts w hw
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact tabSpec_held h _ (·.arenaPorts) ht (regionFits_parts (hfit t ht)).2.1
  · have hj64 : j < 2 ^ 64 := by
      have hs : (arenaLay G.sem G.arena G.arenaP T).w = max 1 (G.arena.logK - 1) := chunk_sum hw
      rw [hs] at hj
      rw [entryVarsOf_one] at hw
      exact Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
    show entryAt [G.arena.logK - 1] _ 2 (placeAlong [G.arena.logK - 1] (rustOrder [G.arena.logK - 1]) 0) j ++ [j] = _
    rw [entryAt_one]
    show _ = arenaEntry T.arena j
    have hjn : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
    unfold arenaEntry heapOf
    rw [hjn]
    split
    · rename_i hlt
      obtain ⟨h0, h1⟩ := h.arena hhosts j hlt
      show [W (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 0 j), W (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 1 j)]
        ++ [j] = _
      rw [h0, h1]; rfl
    · rename_i hge
      have := h.arenaLen hhosts
      rw [show T.arena.getD j (0#64, 0#64) = (0#64, 0#64) by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl]
      rfl

/-- **`PtrHolds` of the hash link**, for a sponge table of at least two instances. -/
theorem placed_hash (h : Placed G W T) (hfit : ∀ t ∈ T.tabs, regionFits (compile t.1) = true)
    (hhosts : (hashLink T).hosts ≠ []) (hcols : G.hash.cols.length = 12) (h1 : 1 ≤ T.spongeLg)
    (hw : entryVarsOf [T.spongeLg] ≤ 32) :
    PtrHolds (R := R) (hashLay G.sem G.hash G.hashP T) W (hashLink T) := by
  have hnc : (hashLay G.sem G.hash G.hashP T).nc = 12 := hcols
  refine ptrHolds_specs _ _ (hashSpecs G T) (hashSpecs_hosts G T).1 (hashSpecs_hosts G T).2 ?_ (fun s hs => ?_)
    (h.hashPtr hhosts) (fun j hj => ?_)
  · show (hashLay G.sem G.hash G.hashP T).nc + 0 = 12
    rw [hnc]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact tabSpec_held h _ (·.lookupHashPorts) ht (regionFits_parts (hfit t ht)).2.2
  · have hs : (hashLay G.sem G.hash G.hashP T).w = T.spongeLg := by
      have : (hashLay G.sem G.hash G.hashP T).w = max 1 T.spongeLg := chunk_sum hw
      rw [this]; omega
    rw [hs] at hj
    show entryAt [T.spongeLg] _ (hashLay G.sem G.hash G.hashP T).nc (placeAlong [T.spongeLg] (rustOrder [T.spongeLg]) 0) j
      ++ [] = _
    rw [List.append_nil, entryAt_one, ite_eq_left hj, hnc]
    show _ = hashEntry T j
    unfold hashEntry spongeRec
    rw [Nat.mod_eq_of_lt hj, List.map_map]
    exact List.map_congr_left fun c hc => h.sponge hhosts j hj c (List.mem_range.mp hc)

end Held

/-! ## 10. Overlapping segments hold no trace -/

/-- **Two regions on one segment.** When two regions of a trace have the same selector in a table no
larger than their segments and the first words of their first lanes differ, no table holds the trace. -/
theorem tooth_overlap (G : Geom) (T : Trace) (t t' : Tab) (ht : t ∈ T.tabs) (ht' : t' ∈ T.tabs)
    (h0 : G.sel t.1 = 0) (h0' : G.sel t'.1 = 0) (hne : laneWord t 0 0 ≠ laneWord t' 0 0) :
    ∀ W, ¬ Placed G W T := by
  intro W h
  have e : ∀ x : Tab, G.sel x.1 = 0 → hostWord G.nv (regGeo G x).ah 0 0 = 0 := fun x hx => by
    unfold hostWord regGeo Geo.ah
    simp [hx]
  have h1 := h.lane t ht 0 (Nat.two_pow_pos _) 0 (Nat.two_pow_pos _)
  have h2 := h.lane t' ht' 0 (Nat.two_pow_pos _) 0 (Nat.two_pow_pos _)
  rw [e t h0] at h1
  rw [e t' h0'] at h2
  exact hne (BitVec.eq_of_toNat_eq (h1.symm.trans h2))

#assert_std_axioms lg_pow adjLay_wf alignedLay_wf placed_adj placed_aligned ptrHolds_specs placed_exec placed_arena
  placed_hash tooth_overlap

end PanZk.Zkvm.HiddenPlacement
