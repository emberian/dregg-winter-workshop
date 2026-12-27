-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenBookSound

/-! # `PanZk.Zkvm.SemVmHiddenHonestTable` — a trace has a table when the segments are disjoint

The converse of `SemVmHiddenBookSound.placed_read`: `Placed` is met by the table the prover writes.
`segments G ws T` lists the segments of a proof with what the prover writes in each: a region's
lanes, the entry, the arena, the sponge's records, the companions, and the one-hot chunks of every
pointer (`hotWord`). When they are pairwise disjoint, as `Layout::tiled_parts` lays them, the table
that writes each segment (`tableOf`) holds the trace (`honest_placed`), so `PtrHolds`, `AdjHolds`
and `AlignedHolds` hold of it. `SemVmHiddenPlacement.tooth_overlap` is why disjointness is asked.
-/

namespace PanZk.Zkvm.HiddenHonestTable

set_option autoImplicit false

open Dsig.Piop.PointerLink (entryVarsOf)
open PanZk.Zkvm.SemVmLinks PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.HiddenPointer (PLay PHost hostWord tgtWord)
open PanZk.Zkvm.HiddenAligned (AHost APort)
open PanZk.Zkvm.HiddenAdjacent (laneWord)
open PanZk.Zkvm.HiddenLayoutWf PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenBookSound

/-! ## 1. Segments -/

/-- A run of words and what is written there. -/
structure Seg where
  base : Nat
  len : Nat
  f : Nat → Nat

def Apart (a c : Seg) : Prop := a.base + a.len ≤ c.base ∨ c.base + c.len ≤ a.base

/-- The table that writes each segment, zero elsewhere. -/
def tableOf : List Seg → Nat → Nat
  | [], _ => 0
  | s :: l, X => if s.base ≤ X ∧ X < s.base + s.len then s.f (X - s.base) else tableOf l X

/-- **Disjoint segments are read back as written.** -/
theorem tableOf_read : ∀ {l : List Seg}, l.Pairwise Apart → ∀ {s : Seg}, s ∈ l → ∀ {x : Nat}, x < s.len →
    tableOf l (s.base + x) = s.f x
  | a :: l, hp, s, hs, x, hx => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
    unfold tableOf
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]
    · have hd := ha s hs
      unfold Apart at hd
      rw [ite_eq_right (by omega)]
      exact tableOf_read hl hs hx

theorem tableOf_lt : ∀ {l : List Seg}, (∀ s ∈ l, ∀ x, s.f x < 2 ^ 64) → ∀ X, tableOf l X < 2 ^ 64
  | [], _, _ => Nat.two_pow_pos 64
  | s :: l, h, X => by
    unfold tableOf
    split
    · exact h s List.mem_cons_self _
    · exact tableOf_lt (fun s' hs => h s' (List.mem_cons_of_mem _ hs)) X

/-- The segment of a lane table, word `w` of lane `u` written `f w u`. -/
def laneSeg (nv : Nat) (h : AHost) (f : Nat → Nat → Nat) : Seg :=
  ⟨2 ^ (h.wv + h.m) * (h.sel % 2 ^ (nv - (h.stride + h.m))), 2 ^ (h.wv + h.m), fun x => f (x % 2 ^ h.wv) (x / 2 ^ h.wv)⟩

theorem laneSeg_read {l : List Seg} (hp : l.Pairwise Apart) {nv : Nat} {h : AHost} {f : Nat → Nat → Nat}
    (hs : laneSeg nv h f ∈ l) {w u : Nat} (hw : w < 2 ^ h.wv) (hu : u < 2 ^ h.m) :
    tableOf l (hostWord nv h w u) = f w u := by
  have hpos := Nat.two_pow_pos h.wv
  have hx : w + 2 ^ h.wv * u < 2 ^ (h.wv + h.m) := by
    rw [Nat.pow_add]
    calc w + 2 ^ h.wv * u < 2 ^ h.wv + 2 ^ h.wv * u := by omega
      _ = 2 ^ h.wv * (u + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  have he : hostWord nv h w u = (laneSeg nv h f).base + (w + 2 ^ h.wv * u) := by
    unfold hostWord laneSeg
    dsimp only
    rw [Nat.mod_eq_of_lt hw, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
    omega
  rw [he, tableOf_read hp hs hx]
  show f ((w + 2 ^ h.wv * u) % 2 ^ h.wv) ((w + 2 ^ h.wv * u) / 2 ^ h.wv) = f w u
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hw, Nat.zero_add]

/-! ## 2. One-hot words -/

/-- The word of `n` given bits. -/
def ofBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => 2 * ofBits n (fun i => f (i + 1)) + (f 0).toNat

theorem ofBits_lt : ∀ (n : Nat) (f : Nat → Bool), ofBits n f < 2 ^ n
  | 0, _ => Nat.one_pos
  | n + 1, f => by
    have := ofBits_lt n fun i => f (i + 1)
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    show 2 * _ + _ < _
    rw [Nat.pow_succ]; omega

theorem ofBits_bit : ∀ (n : Nat) (f : Nat → Bool) (i : Nat), i < n → (ofBits n f).testBit i = f i
  | n + 1, f, 0, _ => by
    show (2 * _ + _).testBit 0 = _
    rw [Nat.testBit_zero]
    cases f 0 <;> simp <;> omega
  | n + 1, f, i + 1, h => by
    show (2 * _ + _).testBit (i + 1) = _
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    rw [Nat.testBit_succ, show (2 * ofBits n (fun i => f (i + 1)) + (f 0).toNat) / 2 = ofBits n fun i => f (i + 1) by omega]
    exact ofBits_bit n (fun i => f (i + 1)) i (Nat.lt_of_succ_lt_succ h)

/-- Digit `i` of the entry `σ` in the layout's chunks. -/
def digit (L : PLay) (σ i : Nat) : Nat := σ / 2 ^ L.sh i % 2 ^ L.wd i

/-- **The word of the pointer `σ`**: in each chunk, the one-hot vector of its digit. -/
def hotWord (L : PLay) (σ : Nat) : Nat :=
  ofBits 64 fun b => (List.range L.d).any fun i => decide (b = L.off i + digit L σ i)

theorem hotWord_lt (L : PLay) (σ : Nat) : hotWord L σ < 2 ^ 64 := by
  unfold hotWord
  exact ofBits_lt 64 _

theorem off_step (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    ((ws.take (i + 1)).map (2 ^ ·)).sum = ((ws.take i).map (2 ^ ·)).sum + 2 ^ ws.getD i 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append,
    show ws.getD i 0 = ws[i] by simp [List.getD_eq_getElem?_getD, hi]]
  rfl

theorem off_le (ws : List Nat) (i : Nat) : ∀ k, i + k ≤ ws.length →
    ((ws.take i).map (2 ^ ·)).sum ≤ ((ws.take (i + k)).map (2 ^ ·)).sum
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    rw [show i + (k + 1) = i + k + 1 by omega, off_step ws (i + k) (by omega)]
    exact Nat.le_trans (off_le ws i k (by omega)) (Nat.le_add_right _ _)

/-- Chunk `i` ends before a later chunk starts. -/
theorem off_lt {L : PLay} {i k : Nat} (hik : i < k) (hk : k < L.d) : L.off i + 2 ^ L.wd i ≤ L.off k := by
  have hk' : k < L.ws.length := hk
  have h1 := off_step L.ws i (by omega)
  have h2 := off_le L.ws (i + 1) (k - (i + 1)) (by omega)
  rw [show i + 1 + (k - (i + 1)) = k by omega] at h2
  show ((L.ws.take i).map (2 ^ ·)).sum + 2 ^ L.ws.getD i 0 ≤ ((L.ws.take k).map (2 ^ ·)).sum
  omega

/-- **The word of a pointer reads as it.** -/
theorem hotWord_reads (L : PLay) (hfit : ∀ i, i < L.d → L.off i + 2 ^ L.wd i ≤ 64) (σ : Nat) (hσ : σ < 2 ^ L.w) :
    ReadsAs L (hotWord L σ) σ := by
  refine ⟨hσ, fun i hi v hv => ?_⟩
  unfold hotWord
  rw [ofBits_bit 64 _ _ (by have := hfit i hi; omega), Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨k, hk, he⟩
    have hk := List.mem_range.mp hk
    have he := of_decide_eq_true he
    have hlt : digit L σ k < 2 ^ L.wd k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have : k = i := by
      rcases Nat.lt_trichotomy k i with h | h | h
      · have := off_lt h hi; omega
      · exact h
      · have := off_lt h hk; omega
    subst this
    show v = digit L σ k
    omega
  · intro h
    exact ⟨i, List.mem_range.mpr hi, decide_eq_true (by rw [h]; rfl)⟩

/-! ## 3. The segments of a trace -/

/-- The pointer segments of a link: one per host, a word per port and lane. -/
def ptrSegs (L : PLay) (ptr : Nat → Nat → Nat → Nat) : List Seg :=
  (List.range L.hosts.length).map fun k => laneSeg L.nv (L.host k).ap fun _ x =>
    hotWord L (ptr k (x % 2 ^ (L.host k).pv) (x / 2 ^ (L.host k).pv))

/-- A table of sponge records at the words `ws` of a slot. -/
def recHost (G : Geom) (m sel : Nat) : AHost := ⟨m, G.hash.stride, sel, []⟩

def recSeg (G : Geom) (ws : List Nat) (m sel : Nat) (val : Nat → Nat → BitVec 64) : Seg :=
  laneSeg G.nv (recHost G m sel) fun w u => (val u (ws.idxOf w)).toNat

/-- **The segments of a proof, with what the prover writes**: `ws` the words of a sponge slot that
hold its record. A segment is there when `sem_vm.rs` lays it: the arena and its pointers when some
port reads it, the sponge and its pointers when some lookup hash port does, the exec pointers of a
width some active region's records have. -/
def segments (G : Geom) (ws : List Nat) (T : Trace) : List Seg :=
  (T.tabs.map fun t => laneSeg G.nv (regGeo G t).ah fun w u => (laneWord t u w).toNat) ++
  ((if (arenaLink T).hosts.isEmpty then [] else
      laneSeg G.nv (entryHost G T) (fun w _ => (T.entry w).toNat) ::
      laneSeg G.nv ⟨G.arena.logK - 1, 1, G.arena.sel, []⟩ (fun w j => (if w = 0 then (T.arena.getD j (0#64, 0#64)).1
        else (T.arena.getD j (0#64, 0#64)).2).toNat) ::
      ptrSegs (arenaLay G.sem G.arena G.arenaP T) (arenaLink T).ptr) ++
  ((if (hashLink T).hosts.isEmpty then [] else
      recSeg G ws T.spongeLg G.hash.sel T.sponge :: ptrSegs (hashLay G.sem G.hash G.hashP T) (hashLink T).ptr) ++
  ((T.tabs.flatMap fun t => ((compile t.1).alignedPorts.zipIdx.filter fun pj => decide (¬ isPerm pj.1)).map fun pj =>
      recSeg G ws (lg t.2.length) (G.comp t.1 pj.2) (T.comp t.1 pj.1)) ++
   ((execWidths T).filter fun W' => !(execParts T.tabs W').isEmpty).flatMap fun W' =>
      ptrSegs (execLay G.sem (G.execP W') T.tabs W') (execLink T W').ptr)))

/-- Every pointer of a real row is an entry of the layout. -/
def PtrsFit (L : PLay) (Lk : Link) : Prop :=
  ∀ k (hk : k < Lk.hosts.length) p, p < Lk.hosts[k].ports.length → ∀ u, u < Lk.hosts[k].lanes.length →
    Lk.ptr k p u < 2 ^ L.w

/-- A lossless pointer encoder. Test all real rows, including disabled ports,
before committing their one-hot words. No check is needed on padding. -/
def checkedPtrSegs (L : PLay) (lk : Link) : Option (List Seg) :=
  let ok := (List.finRange lk.hosts.length).all fun k =>
    (List.range (lk.hosts.get k).ports.length).all fun p =>
      (List.range (lk.hosts.get k).lanes.length).all fun u =>
        let x := lk.ptr k.val p u
        (BitVec.ofNat L.w x).toNat == x
  if ok then some (ptrSegs L lk.ptr) else none

theorem checkedPtrSegs_spec {L : PLay} {lk : Link} {segs : List Seg}
    (ok : checkedPtrSegs L lk = some segs) : PtrsFit L lk ∧ segs = ptrSegs L lk.ptr := by
  unfold checkedPtrSegs at ok
  dsimp only at ok
  split at ok
  · rename_i pass
    refine ⟨fun k hk p hp u hu => ?_, (Option.some.inj ok).symm⟩
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at pass
    have e : (BitVec.ofNat L.w (lk.ptr k p u)).toNat = lk.ptr k p u :=
      pass ⟨k, hk⟩ (by simp) p hp u hu
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (BitVec.ofNat L.w (lk.ptr k p u)).isLt
  · cases ok

/-- What a trace's prover arranges besides disjoint segments: the arena fits its segment, the sponge's
record is at distinct words of its slot, the slots fill the sponge's segment, a checked aligned port
has no more words than the record, and every pointer names an entry. -/
structure HonestShape (G : Geom) (ws : List Nat) (T : Trace) : Prop where
  arena : (arenaLink T).hosts ≠ [] → 1 ≤ G.arena.logK ∧ T.arena.length ≤ 2 ^ (G.arena.logK - 1)
  cols : G.hash.cols = ws.map (64 * ·)
  slot : ∀ w ∈ ws, w < 2 ^ G.hash.stride
  nodup : ws.Nodup
  twelve : ws.length = 12
  sponge : G.hash.tv = 6 + G.hash.stride + T.spongeLg
  comp : ∀ t ∈ T.tabs, ∀ p ∈ (compile t.1).alignedPorts, ¬ isPerm p → p.vals.length ≤ 12
  execPtr : ∀ W', (execLink T W').hosts ≠ [] → execParts T.tabs W' ≠ [] →
    PtrsFit (execLay G.sem (G.execP W') T.tabs W') (execLink T W')
  arenaPtr : (arenaLink T).hosts ≠ [] → PtrsFit (arenaLay G.sem G.arena G.arenaP T) (arenaLink T)
  hashPtr : (hashLink T).hosts ≠ [] → PtrsFit (hashLay G.sem G.hash G.hashP T) (hashLink T)

/-! ## 4. The table holds the trace -/

theorem getD_mem {ws : List Nat} {c : Nat} (hc : c < ws.length) : ws.getD c 0 ∈ ws := by
  simp [List.getD_eq_getElem?_getD, hc]

/-- A record's column is read back. -/
theorem recSeg_read {l : List Seg} (hp : l.Pairwise Apart) {G : Geom} {ws : List Nat} {T : Trace}
    (h : HonestShape G ws T) {m sel : Nat} {val : Nat → Nat → BitVec 64} (hs : recSeg G ws m sel val ∈ l)
    (vs : List Nat) (tv : Nat) (htv : tv = 6 + G.hash.stride + m) {c u : Nat} (hc : c < 12) (hu : u < 2 ^ m) :
    tableOf l (tgtWord G.nv m ⟨vs, tv, sel, 6 + G.hash.stride, G.hash.cols⟩ c u) = (val u c).toNat := by
  have hc' : c < ws.length := by rw [h.twelve]; exact hc
  have hw := h.slot _ (getD_mem hc')
  rw [tgtWord_slot G.nv m G.hash.stride sel vs _ c u (ws.getD c 0)
    (by rw [h.cols]; simp [List.getD_eq_getElem?_getD, hc']) hw tv htv]
  refine (laneSeg_read hp hs hw hu).trans ?_
  rw [show ws.idxOf (ws.getD c 0) = c by
    rw [show ws.getD c 0 = ws[c] by simp [List.getD_eq_getElem?_getD, hc']]
    exact h.nodup.idxOf_getElem c hc']

/-- A link's pointer words are read back as its pointers. -/
theorem ptrSegs_placed {l : List Seg} (hp : l.Pairwise Apart) (L : PLay) (Lk : Link) (sp : List HSpec)
    (hP : L.hosts = sp.filterMap HSpec.pho) (hL : Lk.hosts = sp.filterMap HSpec.lho)
    (hlanes : ∀ s ∈ sp, s.lanes.length ≤ 2 ^ s.m) (hfit : ∀ i, i < L.d → L.off i + 2 ^ L.wd i ≤ 64)
    (hptr : PtrsFit L Lk) (hs : ∀ s ∈ ptrSegs L Lk.ptr, s ∈ l) : PtrPlaced L (tableOf l) Lk := by
  intro k hk p hpp u hu
  rw [pho_map] at hP
  rw [lho_map] at hL
  have hk' : k < (sp.filter HSpec.keep).length := by have := hk; rw [hL] at this; simpa using this
  have hkL : k < L.hosts.length := by rw [hP]; simpa using hk'
  obtain ⟨s, hse⟩ : ∃ s, s = (sp.filter HSpec.keep)[k] := ⟨_, rfl⟩
  have hsm : s ∈ sp := (List.mem_filter.mp (hse ▸ List.getElem_mem hk')).1
  have hhost : L.host k = s.ph := by
    unfold PLay.host; rw [hP]; simp [List.getD_eq_getElem?_getD, hk', hse]
  have hlh : Lk.hosts[k] = s.lh := by
    have : Lk.hosts[k]? = some s.lh := by rw [hL]; simp [hk', hse]
    rw [List.getElem?_eq_getElem hk] at this
    exact Option.some.inj this
  have hσ := hptr k hk p hpp u hu
  rw [hlh] at hpp hu
  have hp2 : p < 2 ^ (L.host k).pv := by rw [hhost]; exact Nat.lt_of_lt_of_le hpp (le_two_pow_lg _)
  have hu2 : u < 2 ^ (L.host k).m := by rw [hhost]; exact Nat.lt_of_lt_of_le hu (hlanes s hsm)
  have hx : p + 2 ^ (L.host k).pv * u < 2 ^ ((L.host k).pv + (L.host k).m) := by
    rw [Nat.pow_add]
    calc p + 2 ^ (L.host k).pv * u < 2 ^ (L.host k).pv + 2 ^ (L.host k).pv * u := by omega
      _ = 2 ^ (L.host k).pv * (u + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hu2
  have hread : tableOf l (ptrWord L k p u) = hotWord L (Lk.ptr k p u) := by
    have := laneSeg_read hp (hs _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hkL, rfl⟩)) (w := 0)
      (u := p + 2 ^ (L.host k).pv * u) (Nat.two_pow_pos _) hx
    refine this.trans ?_
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hp2, Nat.zero_add]
  rw [hread]
  exact fun σ h1 h2 => readsAs_unique ⟨h1, h2⟩ (hotWord_reads L hfit _ hσ)

/-- Placement for the actual segments returned by the checked encoder. -/
theorem checkedPtrSegs_placed {l segs : List Seg} (hp : l.Pairwise Apart) (L : PLay) (lk : Link) (sp : List HSpec)
    (hP : L.hosts = sp.filterMap HSpec.pho) (hL : lk.hosts = sp.filterMap HSpec.lho)
    (hlanes : ∀ s ∈ sp, s.lanes.length ≤ 2 ^ s.m) (hfit : ∀ i, i < L.d → L.off i + 2 ^ L.wd i ≤ 64)
    (ok : checkedPtrSegs L lk = some segs) (hs : ∀ s ∈ segs, s ∈ l) : PtrPlaced L (tableOf l) lk := by
  obtain ⟨fit, rfl⟩ := checkedPtrSegs_spec ok
  exact ptrSegs_placed hp L lk sp hP hL hlanes hfit fit hs

theorem chunks_fit {L : PLay} {n : Nat} (hL : L.ws = chunkWidths n) (h1 : 1 ≤ n) (h : n ≤ 32) :
    ∀ i, i < L.d → L.off i + 2 ^ L.wd i ≤ 64 := fun i hi => by
  have := ((chunkWidths_spec n h1 h).2.2 i (by rw [← hL]; exact hi)).2.2
  rw [← hL] at this
  exact this

theorem not_empty {α : Type} {l : List α} (h : l ≠ []) : ¬ l.isEmpty = true := by simpa using h

/-- **A trace whose segments are disjoint is held by the table its prover writes**, a table of
64-bit words. -/
theorem honest_placed (G : Geom) (ws : List Nat) (T : Trace) (hsh : ShapeOk G T)
    (h : HonestShape G ws T) (hdis : (segments G ws T).Pairwise Apart) :
    Placed G (tableOf (segments G ws T)) T ∧ ∀ X, tableOf (segments G ws T) X < 2 ^ 64 := by
  have inArena : (arenaLink T).hosts ≠ [] → ∀ s ∈ (if (arenaLink T).hosts.isEmpty then [] else
      laneSeg G.nv (entryHost G T) (fun w _ => (T.entry w).toNat) ::
      laneSeg G.nv ⟨G.arena.logK - 1, 1, G.arena.sel, []⟩ (fun w j => (if w = 0 then (T.arena.getD j (0#64, 0#64)).1
        else (T.arena.getD j (0#64, 0#64)).2).toNat) ::
      ptrSegs (arenaLay G.sem G.arena G.arenaP T) (arenaLink T).ptr), s ∈ segments G ws T := fun _ s hs =>
    List.mem_append_right _ (List.mem_append_left _ hs)
  have inHash : ∀ s ∈ (if (hashLink T).hosts.isEmpty then [] else
      recSeg G ws T.spongeLg G.hash.sel T.sponge :: ptrSegs (hashLay G.sem G.hash G.hashP T) (hashLink T).ptr),
      s ∈ segments G ws T := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hs))
  have lanes : ∀ (psel : SemSrc → Nat) (ports : CompiledSemRegion → List Port), ∀ s ∈ T.tabs.map (tabSpec G psel ports),
      s.lanes.length ≤ 2 ^ s.m := fun psel ports s hs => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    exact le_two_pow_lg _
  refine ⟨⟨fun t ht u hu w hw => ?_, fun hh w hw => ?_, fun hh => (h.arena hh).2, fun hh j hj => ?_,
    fun hh j hj c hc => ?_, fun t ht p hp hperm u hu c hc => ?_, fun W' hh hparts => ?_, fun hh => ?_, fun hh => ?_⟩,
    tableOf_lt fun s hs x => ?_⟩
  · exact laneSeg_read hdis (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)) hw hu
  · refine laneSeg_read (h := entryHost G T) (f := fun w _ => (T.entry w).toNat) hdis (inArena hh _ ?_) hw (Nat.two_pow_pos _)
    rw [ite_eq_right (not_empty hh)]
    exact List.mem_cons_self
  · have hk := (h.arena hh).1
    have hm : laneSeg G.nv ⟨G.arena.logK - 1, 1, G.arena.sel, []⟩ (fun w j => (if w = 0 then (T.arena.getD j (0#64, 0#64)).1
        else (T.arena.getD j (0#64, 0#64)).2).toNat) ∈ segments G ws T := by
      refine inArena hh _ ?_
      rw [ite_eq_right (not_empty hh)]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have e : ∀ c, c < 2 → [0, 64].getD c 0 = 64 * c := fun c hc => by
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl
    constructor
    · refine (congrArg _ (tgtWord_slot G.nv (G.arena.logK - 1) 1 G.arena.sel [] _ 0 j 0 (e 0 (by decide)) (by decide)
        (6 + G.arena.logK) (by omega))).trans ?_
      exact laneSeg_read hdis hm (w := 0) (show 0 < 2 ^ 1 by decide) hj
    · refine (congrArg _ (tgtWord_slot G.nv (G.arena.logK - 1) 1 G.arena.sel [] _ 1 j 1 (e 1 (by decide)) (by decide)
        (6 + G.arena.logK) (by omega))).trans ?_
      exact laneSeg_read hdis hm (w := 1) (show 1 < 2 ^ 1 by decide) hj
  · refine recSeg_read hdis h (inHash _ ?_) [] _ h.sponge hc hj
    rw [ite_eq_right (not_empty hh)]
    exact List.mem_cons_self
  · refine recSeg_read hdis h (val := T.comp t.1 p) ?_ p.vals _ rfl (Nat.lt_of_lt_of_le hc (h.comp t ht p hp hperm))
      (Nat.lt_of_lt_of_le hu (le_two_pow_lg _))
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨(p, (compile t.1).alignedPorts.idxOf p), List.mem_filter.mpr
        ⟨?_, by simpa using hperm⟩, rfl⟩⟩))))
    rw [List.mk_mem_zipIdx_iff_getElem?]
    have hj := List.idxOf_lt_length_of_mem hp
    rw [List.getElem?_eq_getElem hj]
    exact congrArg some (List.getElem_idxOf hj)
  · refine ptrSegs_placed hdis _ _ (execSpecs G T W') (execSpecs_hosts G T W').1 (execSpecs_hosts G T W').2 (lanes _ _)
      (chunks_fit rfl (one_le_entryVarsOf _) (hsh.exec W' hh hparts)) (h.execPtr W' hh hparts) fun s hs => ?_
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨W', List.mem_filter.mpr ⟨width_mem T W' hh, by simpa using hparts⟩, hs⟩))))
  · refine ptrSegs_placed hdis _ _ (arenaSpecs G T) (arenaSpecs_hosts G T).1 (arenaSpecs_hosts G T).2 (fun s hs => ?_)
      (chunks_fit rfl (one_le_entryVarsOf _) (hsh.arena hh).2) (h.arenaPtr hh) fun s hs => inArena hh _ ?_
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_refl 1
      · exact lanes _ _ s hs
    · rw [ite_eq_right (not_empty hh)]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)
  · refine ptrSegs_placed hdis _ _ (hashSpecs G T) (hashSpecs_hosts G T).1 (hashSpecs_hosts G T).2 (lanes G.hashP (·.lookupHashPorts))
      (chunks_fit rfl (one_le_entryVarsOf _) (hsh.hash hh).2.2.2) (h.hashPtr hh) fun s hs => inHash _ ?_
    rw [ite_eq_right (not_empty hh)]
    exact List.mem_cons_of_mem _ hs
  · have hot : ∀ (L : PLay) (ptr : Nat → Nat → Nat → Nat), s ∈ ptrSegs L ptr → s.f x < 2 ^ 64 := fun L ptr hs => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
      show hotWord L _ < 2 ^ 64
      exact hotWord_lt L _
    unfold segments at hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs; exact BitVec.isLt _
    rcases List.mem_append.mp hs with hs | hs
    · split at hs
      · exact absurd hs List.not_mem_nil
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact BitVec.isLt _
        rcases List.mem_cons.mp hs with rfl | hs
        · exact BitVec.isLt _
        · exact hot _ _ hs
    rcases List.mem_append.mp hs with hs | hs
    · split at hs
      · exact absurd hs List.not_mem_nil
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact BitVec.isLt _
        · exact hot _ _ hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨t, _, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨pj, _, rfl⟩ := List.mem_map.mp hs
      exact BitVec.isLt _
    · obtain ⟨W', _, hs⟩ := List.mem_flatMap.mp hs
      exact hot _ _ hs

/-- The words of the hiding sponge's record in its slot (`keccak_zk_record_words`). -/
def zkWords (rounds : Nat) : List Nat := List.range 8 ++ (List.range 4).map (25 * rounds + ·)

/-- **The hiding sponge's geometry meets `HonestShape`'s conditions on the record**, for
TurboSHAKE12 and Keccak-256. -/
theorem zkWords_ok : ∀ rounds ∈ [12, 24], ∀ lh sel, (zkHash rounds lh sel).cols = (zkWords rounds).map (64 * ·) ∧
    (∀ w ∈ zkWords rounds, w < 2 ^ (zkHash rounds lh sel).stride) ∧ (zkWords rounds).Nodup ∧
    (zkWords rounds).length = 12 ∧ (zkHash rounds lh sel).tv = 6 + (zkHash rounds lh sel).stride + lh := by
  have h : ∀ rounds ∈ [12, 24], (∀ w ∈ zkWords rounds, w < 2 ^ lg (25 * (rounds + 1))) ∧ (zkWords rounds).Nodup := by
    kernel_decide
  exact fun rounds hr lh sel => ⟨rfl, (h rounds hr).1, (h rounds hr).2, rfl, rfl⟩

/-- A pointer word with two bits of one chunk set names no entry: here chunk 0 of a two-bit pointer. -/
theorem tooth_two_hot : ∀ σ, ¬ ReadsAs ⟨10, [], false, [2], []⟩ 3 σ := by
  intro σ h
  have h0 := h.2 0 (by decide) 0 (by decide)
  have h1 := h.2 0 (by decide) 1 (by decide)
  have e0 : 0 = σ / 2 ^ 0 % 2 ^ 2 := of_decide_eq_true (h0.symm.trans (by decide : Nat.testBit 3 (0 + 0) = true))
  have e1 : 1 = σ / 2 ^ 0 % 2 ^ 2 := of_decide_eq_true (h1.symm.trans (by decide : Nat.testBit 3 (0 + 1) = true))
  exact absurd (e0.trans e1.symm) (by decide)

#assert_std_axioms tableOf_read laneSeg_read hotWord_reads recSeg_read ptrSegs_placed honest_placed zkWords_ok tooth_two_hot

end PanZk.Zkvm.HiddenHonestTable
