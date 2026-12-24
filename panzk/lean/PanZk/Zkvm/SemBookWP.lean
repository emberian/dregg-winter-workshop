import Lean
import PanZk.Zkvm.SemVmRegionsEmit
import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.SemDsl
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.SemBookWP` — Whole-Book Relational Verification Engine (`BookSem → TargetSpec`)

Bridges `PanZk.Zkvm.SemDsl` and arbitrary emitted `SemSrc` programs directly to
`PanZk.Zkvm.SemVmRefine` (`BookSem`, `book_sound`, `book_sound_ports`, `entry_sound`,
`entryCircuit_sound`) for multi-region `SemBook`s with cross-region `callW`, row-0 anchored
`callRow0W`, adjacent/inductive `callNextW` loops, and certified immutable arena tables after
`BuildTableTree` freeze:

1. **Region Contract Table (`BookContracts book`):**
   Assigns each `regionId : Nat` a relational specification
   `Spec_r (mem : Heap) (arg0 arg1 : BitVec 64) (carry : List (BitVec 64)) (ret : BitVec 64) : Prop`.
2. **Certified Read-Only Arena Tables (`CertifiedTable`, `readCertifiedPtrW`):**
   Formalizes table-tree certification (`cnt ≤ 2 ^ depth`, blocking `audit1` `[C-01]` by
   construction) together with a negative falsifiability tooth `tooth_c01_uncertified_depth_overflow`.
3. **Decidable Active Row-0 Anchoring Gate (`checkBookAnchors`, Typed `AnchoredTarget`):**
   Statically verifies unique region IDs, valid costs, single-port chains (`peeksChains`), and
   *unconditionally active* row-0 anchoring across **all** `chainedRegions` (`peeked ++ shiftReaders`)
   while forbidding unanchored `PointerLink` calls into chained tables — closing `audit1` `[H-02]`
   (both unanchored `SOp.peek` producers and dead `en = 0` `callRow0` guards!).
4. **Dual Modular Verification Engines (`SemBWP` + `sem_bvcgen` & `OpsBWPEnv` + `sop_bvcgen`):**
   - `SemBWP` + `sem_bvcgen`: automatic backward-propagating environment WP over `SemDsl` (`SemM`)
     with zero manual `es.log` suffix plumbing (`consReadW`, `hashReadW`, `consAllocW`, `hashAllocW`,
     `hash8W`, `readCertifiedPtrW`, `callW`, `callRow0W`, `callNextW`, `outlineCallW`).
   - `OpsBWPEnv` + `sop_bvcgen`: zero-`omega`, $O(N \log N)$ binary-trie (`ValEnv`) symbolic
     execution engine over raw emitted `SemSrc` (`List SOp`) regions.
5. **Master Soundness Theorems (`prove_sembook_sound`, `prove_sembook_compiled_ports_sound`,
   `prove_sembook_entry_circuit_sound`):**
   If every region in `book` satisfies `RegionSatisfiesContract` and `checkBookAnchors book entryId = true`,
   any satisfying `SemVm` execution (`BookSem`, compiled region slab tables, or top-level
   `entryCircuit`) establishes `Contracts entryId` at the root!
-/

namespace PanZk.Zkvm.SemBookWP

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## 1. Region Contract Tables & Append-Only Environment Log Monotonicity -/

/-- Existential immutable pair-cell arena (`cell ↦ (fst, snd)`). -/
abbrev Heap := BitVec 64 → BitVec 64 × BitVec 64

/-- Sponge input/output relation (`ins_8 ++ outs_4 ↦ Prop`). -/
abbrev SpongeRel := List (BitVec 64) → Prop

/-- Relational specification of a single region:
`Spec_r (mem : Heap) (arg0 arg1 : BitVec 64) (carry : List (BitVec 64)) (ret : BitVec 64) : Prop`. -/
abbrev RegionContract :=
  Heap → BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64 → Prop

/-- Whole-book contract table assigning each region ID `r : Nat` its relational specification. -/
abbrev BookContracts (_book : SemBook) := Nat → RegionContract

/-- Subcall validity predicate induced by a `BookContracts` table: every non-trapping (`status = 0`)
subcall record satisfies its callee's relational contract. -/
def ContractCallOk {book : SemBook} (Contracts : BookContracts book) (mem : Heap) (c : SRec) : Prop :=
  c.status = 0#64 → Contracts c.region.toNat mem c.arg0 c.arg1 c.carry c.ret

/-- Combined per-query environment invariant: heap/sponge `ReplyOk` plus `CallOk` on every logged
subcall or static read. -/
def EnvLogOk (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop) (qr : Query × Reply) : Prop :=
  ReplyOk mem sponge qr ∧ (∀ c, callRec qr = some c → CallOk c)

/-- Every word-only `SOp` strictly extends `es.log` by appending zero or more entries. -/
theorem estep_log_extends (es : ESt) (op : SOp) (h : op.noField = true) :
    ∃ extra : List (Query × Reply), (estep es op).log = es.log ++ extra := by
  have hnil : ∀ l : List (Query × Reply), l = l ++ [] := fun l => (List.append_nil l).symm
  cases op with
  | const _ | xor _ _ | not _ | and _ _ | or _ _ | shift _ _ | add _ _ | sub _ _
  | mul _ _ | ltu _ _ | isZero _ | neZero _ | bit0 _ | mux _ _ _ =>
    exact ⟨[], hnil es.log⟩
  | trap c =>
    simp only [estep, trapOp]
    split <;> exact ⟨[], hnil es.log⟩
  | consRead c p =>
    simp only [estep, readOp]
    split
    · exact ⟨[(.read (es.v p), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | consAlloc c f s =>
    simp only [estep, allocOp]
    split
    · exact ⟨[(.alloc [(es.v f, es.v s)], es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | hashRead c p =>
    simp only [estep, hashReadOp]
    split
    · exact ⟨[(.read (es.v p), es.reply), (.read (es.v p ^^^ 1#64), (es.ask (.read (es.v p))).reply)],
        by simp [ESt.pushAll, ESt.ask, List.append_assoc]⟩
    · exact ⟨[], hnil es.log⟩
  | hashAlloc c v0 v1 v2 v3 =>
    simp only [estep, allocOp]
    split
    · exact ⟨[(.alloc [(es.v v0, es.v v1), (es.v v2, es.v v3)], es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | hash c ins =>
    simp only [estep, hashOp]
    split
    · exact ⟨[(.hash (ins.map es.v) 4, es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | call c k a0 a1 cs adj =>
    simp only [estep, callOp]
    split
    · exact ⟨[(.call (es.v k) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | callRow0 c src a0 a1 cs =>
    simp only [estep, callOp]
    split
    · exact ⟨[(.call (BitVec.ofNat 64 src) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | hashAl ins nout =>
    exact ⟨[(.hash (ins.map es.v) nout, es.reply)], rfl⟩
  | look c src pos a0 a1 cs =>
    simp only [estep, lookOp]
    split
    · exact ⟨[(.look (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | peek c src pos n =>
    simp only [estep, peekOp]
    split
    · exact ⟨[(.peek (BitVec.ofNat 64 src), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | tread c key tbl pos n =>
    simp only [estep, treadOp]
    split
    · exact ⟨[(.table (normTbl n tbl) (es.v key), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | block c ins =>
    exact ⟨[(.block c.val ((List.range c.val.inputWords).map fun i => (ins.map es.v).getD i 0#64), es.reply)], rfl⟩
  | twistRd p cell c a =>
    simp only [estep, twistRdOp]
    split
    · exact ⟨[(.twistRd p cell (es.v a), es.reply)], rfl⟩
    · exact ⟨[], hnil es.log⟩
  | twistWr cell v =>
    exact ⟨[(.twistWr cell (es.v v), es.reply)], rfl⟩
  | reserve n =>
    exact ⟨[], hnil es.log⟩
  | extLin _ _ => simp [SOp.noField] at h
  | extMul _ _ => simp [SOp.noField] at h
  | extFromWords _ => simp [SOp.noField] at h
  | extToWords _ => simp [SOp.noField] at h

theorem evalSOps_log_extends : ∀ (ops : List SOp) (es : ESt),
    (∀ op ∈ ops, op.noField = true) →
    ∃ extra : List (Query × Reply), (evalSOps ops es).log = es.log ++ extra
  | [], es, _ => ⟨[], by simp⟩
  | op :: ops, es, h => by
    obtain ⟨e₁, he₁⟩ := estep_log_extends es op (h op List.mem_cons_self)
    obtain ⟨e₂, he₂⟩ := evalSOps_log_extends ops (estep es op)
      (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨e₁ ++ e₂, by simp only [evalSOps_cons, he₂, he₁, List.append_assoc]⟩

theorem envLogOk_of_log_extends {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {log₁ log₂ : List (Query × Reply)}
    (hext : ∃ extra, log₂ = log₁ ++ extra)
    (h₂ : ∀ qr ∈ log₂, EnvLogOk mem sponge CallOk qr) :
    ∀ qr ∈ log₁, EnvLogOk mem sponge CallOk qr := by
  obtain ⟨extra, rfl⟩ := hext
  exact fun qr hqr => h₂ qr (List.mem_append_left extra hqr)

/-! ## 2. Certified Immutable Arena Tables After `BuildTableTree` Freeze (`[C-01]` Defense) -/

/-- Certified 1-cell-per-index pointer/value table in `ExistentialHeap` `mem` starting at `arrBase`:
every entry `idx < cnt` satisfies `EntrySpec idx (mem (arrBase + idx)).2`. -/
def CertifiedTable (mem : Heap) (arrBase : BitVec 64) (cnt : Nat)
    (EntrySpec : Nat → BitVec 64 → Prop) : Prop :=
  ∀ idx : Nat, idx < cnt → EntrySpec idx (mem (arrBase + BitVec.ofNat 64 idx)).2

/-- Sub-range `[lo, hi)` invariant computed by divide-and-conquer `BuildTableTree` regions. -/
def CertifiedTableRange (mem : Heap) (arrBase : BitVec 64) (lo hi cnt : Nat)
    (EntrySpec : Nat → BitVec 64 → Prop) : Prop :=
  ∀ idx : Nat, lo ≤ idx → idx < hi → idx < cnt →
    EntrySpec idx (mem (arrBase + BitVec.ofNat 64 idx)).2

/-- Divide-and-conquer binary merge for `BuildTableTree`. -/
theorem certifiedTableRange_merge {mem : Heap} {arrBase : BitVec 64}
    {lo half cnt : Nat} {EntrySpec : Nat → BitVec 64 → Prop}
    (hL : CertifiedTableRange mem arrBase lo (lo + half) cnt EntrySpec)
    (hR : lo + half < cnt → CertifiedTableRange mem arrBase (lo + half) (lo + 2 * half) cnt EntrySpec) :
    CertifiedTableRange mem arrBase lo (lo + 2 * half) cnt EntrySpec := by
  intro idx hlo hhi hcnt
  by_cases hmid : idx < lo + half
  · exact hL idx hlo hmid hcnt
  · have hlt : lo + half < cnt := by omega
    exact hR hlt idx (by omega) hhi hcnt

/-- **Table-Tree Freeze Soundness (`[C-01]` Guard Theorem):**
Once `BuildTableTree` certifies `[0, 2 ^ depth)` **AND** verifies `cnt ≤ 2 ^ depth`, every index
`idx < cnt` in `arrBase` is guaranteed certified (`CertifiedTable`). -/
theorem certifiedTable_of_tree_freeze {mem : Heap} {arrBase : BitVec 64}
    {depth cnt : Nat} {EntrySpec : Nat → BitVec 64 → Prop}
    (hBound : cnt ≤ 2 ^ depth)
    (hTree : CertifiedTableRange mem arrBase 0 (2 ^ depth) cnt EntrySpec) :
    CertifiedTable mem arrBase cnt EntrySpec :=
  fun idx hidx => hTree idx (Nat.zero_le idx) (Nat.lt_of_lt_of_le hidx hBound) hidx

/-- **Negative Tooth (`tooth_c01_uncertified_depth_overflow`):**
If `cnt ≤ 2 ^ depth` is omitted (`depth = 0, cnt = 2`, so `2 ^ depth = 1 < 2`), a forged heap
entry at `idx = 1` satisfies `CertifiedTableRange mem 0#64 0 (2 ^ 0) 2` while violating
`CertifiedTable mem 0#64 2` — mechanizing `audit1` `[C-01]`. -/
theorem tooth_c01_uncertified_depth_overflow :
    let forgedHeap : Heap := fun a => if a = 0#64 then (0#64, 42#64) else (0#64, 0xDEAD#64)
    let GoodEntry : Nat → BitVec 64 → Prop := fun _ v => v = 42#64
    CertifiedTableRange forgedHeap 0#64 0 (2 ^ 0) 2 GoodEntry ∧
    ¬ CertifiedTable forgedHeap 0#64 2 GoodEntry := by
  dsimp only
  refine ⟨fun idx _ hlt1 _ => ?_, fun hAll => ?_⟩
  · have h0 : idx = 0 := by omega
    subst h0; decide
  · have h1 := hAll 1 (by decide)
    exact absurd h1 (by decide)

/-- Typed `SemDsl` read of a certified table entry `arrBase[idx]` with automatic `idx < cnt` trap. -/
def readCertifiedPtrW (arrBase idx cnt : W .u64) : SemM (W .u64 × W .u64) := do
  requireLtW idx cnt
  let addr ← (arrBase +w idx)
  consReadW addr.toConsPtr

/-! ## 3. Decidable Structural & Active Row-0 Anchoring Gate (`checkBookAnchors`, Closing `[H-02]`) -/

/-- Decidable duplicate-free check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupNat xs

private theorem nodupNat_map_inj {α : Type} (f : α → Nat) :
    ∀ {xs : List α}, nodupNat (xs.map f) = true →
      ∀ s₁ ∈ xs, ∀ s₂ ∈ xs, f s₁ = f s₂ → s₁ = s₂
  | [], _, s₁, hs₁, _, _, _ => nomatch hs₁
  | hd :: tl, h, s₁, hs₁, s₂, hs₂, hfeq => by
    simp only [List.map_cons, nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : f hd ∉ tl.map f := fun hm => by
      have hc : (tl.map f).contains (f hd) = true := List.contains_iff_mem.mpr hm
      rw [hc] at h; exact absurd h.1 (by decide)
    simp only [List.mem_cons] at hs₁ hs₂
    rcases hs₁ with rfl | hs₁ <;> rcases hs₂ with rfl | hs₂
    · rfl
    · exfalso; exact hnot (hfeq ▸ List.mem_map_of_mem hs₂)
    · exfalso; exact hnot (hfeq.symm ▸ List.mem_map_of_mem hs₁)
    · exact nodupNat_map_inj f h.2 s₁ hs₁ s₂ hs₂ hfeq

/-- Every region of `book` satisfies `1 ≤ cost < 2 ^ 64`. -/
def checkBookCosts (book : SemBook) : Bool :=
  book.srcs.all fun s => decide (1 ≤ s.cost ∧ s.cost < 2 ^ 64)

theorem checkBookCosts_sound {book : SemBook} (h : checkBookCosts book = true) :
    ∀ src ∈ book.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src hsrc
  have ha := List.all_eq_true.mp h src hsrc
  exact of_decide_eq_true ha

/-- Every region of `book` has a unique `regionId < 2 ^ 64`. -/
def checkUniqueRegionIds (book : SemBook) : Bool :=
  (book.srcs.all fun s => decide (s.regionId < 2 ^ 64)) &&
  nodupNat (book.srcs.map SemSrc.regionId)

theorem uniqueRegionIds_lt {book : SemBook} (h : checkUniqueRegionIds book = true) :
    ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
  simp only [checkUniqueRegionIds, Bool.and_eq_true] at h
  intro src hsrc
  exact of_decide_eq_true (List.all_eq_true.mp h.1 src hsrc)

theorem uniqueRegionIds_eq_of_bv {book : SemBook} (h : checkUniqueRegionIds book = true) :
    ∀ s₁ ∈ book.srcs, ∀ s₂ ∈ book.srcs,
      BitVec.ofNat 64 s₁.regionId = BitVec.ofNat 64 s₂.regionId → s₁ = s₂ := by
  simp only [checkUniqueRegionIds, Bool.and_eq_true] at h
  intro s₁ hs₁ s₂ hs₂ hbv
  have h1 : s₁.regionId < 2 ^ 64 := of_decide_eq_true (List.all_eq_true.mp h.1 s₁ hs₁)
  have h2 : s₂.regionId < 2 ^ 64 := of_decide_eq_true (List.all_eq_true.mp h.1 s₂ hs₂)
  have hid : s₁.regionId = s₂.regionId := by
    have ht := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
    exact ht
  exact nodupNat_map_inj SemSrc.regionId h.2 s₁ hs₁ s₂ hs₂ hid

/-- Static analysis state over `src.ops`:
- `n`: current SSA wire count (`es.vals.length`)
- `trueWires`: SSA indices statically guaranteed to have `bit 0 = true` (e.g. `1#64`, `allOnes`,
  and `.and` of two `trueWires`)
- `constWires`: `(wireIdx, constNatVal)` pairs for static `.const` wires
- `row0Targets`: targets of `.callRow0 c target` or keyed `.look c target (.row 0)` where `c ∈ trueWires`
- `constCalls`: targets of `.call c k` (`adj = false`) where `c ∈ trueWires` and `k ∈ constWires`
- `allLookupCallsKnownOut`: whether every non-adjacent `.call` targets a static `.const` wire
  outside `forbiddenChained`. -/
structure StaticOpScan where
  n          : Nat
  trueWires  : List Nat
  constWires : List (Nat × Nat)
  row0Targets : List Nat
  constCalls  : List Nat
  lookupSafe  : Bool

def lookupConstNat (cw : List (Nat × Nat)) (idx : Nat) : Option Nat :=
  (cw.find? fun p => p.1 == idx).map Prod.snd

def stepStaticOpScan (forbiddenChained : List Nat) (st : StaticOpScan) (op : SOp) : StaticOpScan :=
  if !op.noField then
    { st with lookupSafe := false }
  else
    match op with
    | .const c =>
      let tw' := if c.getLsbD 0 then st.n :: st.trueWires else st.trueWires
      let cw' := (st.n, c.toNat) :: st.constWires
      { st with n := st.n + 1, trueWires := tw', constWires := cw' }
    | .and a b =>
      let tw' := if st.trueWires.contains a && st.trueWires.contains b then st.n :: st.trueWires else st.trueWires
      { st with n := st.n + 1, trueWires := tw' }
    | .callRow0 c target _ _ _ =>
      let r0' := if st.trueWires.contains c then target :: st.row0Targets else st.row0Targets
      { st with n := st.n + 1, row0Targets := r0' }
    | .look c target pos _ _ _ =>
      let r0' := if st.trueWires.contains c && pos == .row 0 then target :: st.row0Targets else st.row0Targets
      { st with n := st.n + 4, row0Targets := r0' }
    | .call c k _ _ _ adj =>
      if adj then
        { st with n := st.n + 1 }
      else
        match lookupConstNat st.constWires k with
        | some kv =>
          let cc' := if st.trueWires.contains c then kv :: st.constCalls else st.constCalls
          let ok' := st.lookupSafe && !(forbiddenChained.contains kv)
          { st with n := st.n + 1, constCalls := cc', lookupSafe := ok' }
        | none =>
          let ok' := st.lookupSafe && forbiddenChained.isEmpty
          { st with n := st.n + 1, lookupSafe := ok' }
    | _ =>
      { st with n := st.n + op.outs }

def scanRegionOps (forbiddenChained : List Nat) (src : SemSrc) : StaticOpScan :=
  src.ops.foldl (stepStaticOpScan forbiddenChained)
    { n := 2 + src.ncarry, trueWires := [], constWires := [], row0Targets := [], constCalls := [], lookupSafe := true }

/-- Targets unconditionally anchored at physical row `0` whenever `src` finishes with `status = 0`. -/
def uncondRow0Targets (src : SemSrc) : List Nat :=
  (scanRegionOps [] src).row0Targets

/-- Targets unconditionally called via static-callee `SP.call` whenever `src` finishes with `status = 0`. -/
def uncondConstCalls (src : SemSrc) : List Nat :=
  (scanRegionOps [] src).constCalls

/-- Compute the set of regions unconditionally activated on every `status = 0` run starting at `entryId`. -/
def activeExecRegions (book : SemBook) (entryId : Nat) : List Nat :=
  if !(book.srcs.any fun s => s.regionId == entryId) then
    []
  else
    (List.range book.srcs.length).foldl
      (fun acc _ =>
        let nexts := book.srcs.flatMap fun s =>
          if acc.contains s.regionId then
            uncondRow0Targets s ++ uncondConstCalls s
          else []
        (acc ++ nexts).eraseDups)
      [entryId]

/-- Region `target` has its physical row `0` actively anchored on every non-trapping run from
`entryId`: either `target == entryId` or some unconditionally active region issues an unguarded
(`bit 0 = true`) `callRow0` / keyed `.row 0` pin to `target`. -/
def activelyRow0Anchored (book : SemBook) (entryId target : Nat) : Bool :=
  let active := activeExecRegions book entryId
  (target == entryId && book.srcs.any (fun s => s.regionId == entryId)) ||
  book.srcs.any fun s =>
    active.contains s.regionId && (uncondRow0Targets s).contains target

/-- **Decidable Whole-Book Structural & Active Row-0 Anchoring Gate (`checkBookAnchors`):**
1. `checkBookCosts book`: every region satisfies `1 ≤ cost < 2^64`.
2. `checkUniqueRegionIds book`: all `regionId`s are distinct and `< 2^64`.
3. `peeksChains book`: every region in `chainedRegions book` (`peeked ++ shiftReaders`) has
   `adjPorts.length == 1`.
4. Every region in `chainedRegions book` (BOTH `peeked` AND `shiftReaders`!) is
   `activelyRow0Anchored book entryId` (rejecting dead `en = 0` / branch-guarded `callRow0`s!).
5. No region issues an unanchored `PointerLink` (`adj = false, row0 = none`) `.call` that could
   land mid-chain at `P[k]` (`k > 0`) of any region in `chainedRegions book`! -/
def checkBookAnchors (book : SemBook) (entryId : Nat := 0) : Bool :=
  let chained := chainedRegions book
  checkBookCosts book &&
  checkUniqueRegionIds book &&
  peeksChains book &&
  (book.srcs.any fun s => s.regionId == entryId) &&
  chained.all (activelyRow0Anchored book entryId) &&
  book.srcs.all (fun s => (scanRegionOps chained s).lookupSafe)

/-- Phantom-certified row-0 anchored target handle for `SemDsl`: makes unanchored `SOp.peek`
(`audit1` `[H-02]`) unrepresentable by typing! -/
structure AnchoredTarget (book : SemBook) (entryId : Nat) where
  regionId : Nat
  anchored : activelyRow0Anchored book entryId regionId = true

/-- Guarded positional `SOp.peek` restricted statically to a certified `AnchoredTarget`. -/
def peekAnchoredW {book : SemBook} {entryId : Nat}
    (target : AnchoredTarget book entryId) (pos : StaticAt) (ncarry : Nat := 0) :
    SemM (List (W .u64)) := fun g => do
  let a ← CertSP.emitOp (.peek g.id target.regionId pos ncarry) rfl
  return (List.range (6 + ncarry)).map fun i => ⟨a + i⟩

/-! ### `[H-02]` Soundness & Negative Falsifiability Teeth on `checkBookAnchors` -/

/-- `SemVmRefine.staticReadsBook` passes `checkBookAnchors`! -/
theorem staticReadsBook_anchors_ok :
    checkBookAnchors PanZk.Zkvm.SemVmRegionsEmit.staticReadsBook 0 = true := by
  decide +kernel

/-- `SemVmRefine.unanchoredStaticReadsBook` is rejected by `checkBookAnchors`. -/
theorem unanchoredStaticReadsBook_anchors_rejected :
    checkBookAnchors unanchoredStaticReadsBook 0 = false := by
  decide +kernel

/-- `[H-02]` Exploit A: a region calling `SP.callRow0` under a **dead `en = 0` guard** (`z = 0#64`)
and peeking region `1`. Notice `SemVmRefine.hasRow0Anchor` returns `true` (syntactic scan), while
`checkBookAnchors` **catches and rejects** the dead guard! -/
def deadGuardRow0Start : SemSrc := SP.region 0 "dead_guard_row0_start" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let _ ← SP.callRow0 z 1 z one [z]
  let r ← SP.peek one 1 (.row 0) 1
  return r.getD 3 0

def deadGuardRow0Book : SemBook :=
  { name := "dead_guard_row0", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [deadGuardRow0Start, PanZk.Zkvm.SemVmRegionsEmit.staticReadsTbl] }

theorem tooth_h02_dead_guard_row0_rejected :
    hasRow0Anchor deadGuardRow0Book 1 = true ∧
    checkBookAnchors deadGuardRow0Book 0 = false := by
  decide +kernel

/-- `[H-02]` Exploit B: a region calling producer `1` via unanchored `SP.callC` (`PointerLink`,
allowing a forged prefix `P[0..k-1]`!) and reading `1` via `SOp.peek`. Notice
`SemVmRefine.originAnchored` returns `true` (since `shiftReaders = []`), while `checkBookAnchors`
**catches and rejects** the unanchored `SOp.peek` producer! -/
def peekViaLookupStart : SemSrc := SP.region 0 "peek_via_lookup_start" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let tblId ← SP.const 1#64
  let _ ← SP.callC one tblId z one [z]
  let r ← SP.peek one 1 (.row 0) 1
  return r.getD 3 0

def peekViaLookupBook : SemBook :=
  { name := "peek_via_lookup", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [peekViaLookupStart, PanZk.Zkvm.SemVmRegionsEmit.staticReadsTbl] }

theorem tooth_h02_peek_without_row0_rejected :
    originAnchored peekViaLookupBook = true ∧
    checkBookAnchors peekViaLookupBook 0 = false := by
  decide +kernel

/-! ## 4. Relational `SemBWP` Engine & `sem_bvcgen` Tactic for Monadic `SemDsl` (`SemM`) Regions -/

/-- **Environment-Aware Compositional Weakest-Precondition Judgment (`SemBWP`).**
Propagates `Agree V`, `status = 0#64`, **AND** `∀ qr ∈ log, EnvLogOk mem sponge CallOk qr`
automatically backwards across every monadic bind (`SemBWP.step`) and guard narrowing
(`bwp_withGuard_bind`), eliminating manual `es.log` prefix/suffix bookkeeping! -/
structure SemBWP (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (V : Nat → BitVec 64) (g : W .mask) (gVal : Bool) (n : Nat) (es : ESt)
    {α : Type} (m : SemM α) (Post : α → Nat → ESt → Prop) : Prop where
  hold :
    es.vals.length = n →
    g.id < n →
    (V g.id).getLsbD 0 = gVal →
    Agree V (evalSOps (runSem m g n).2.2 es) →
    (evalSOps (runSem m g n).2.2 es).status = 0#64 →
    (∀ qr ∈ (evalSOps (runSem m g n).2.2 es).log, EnvLogOk mem sponge CallOk qr) →
    Post (runSem m g n).1 (runSem m g n).2.1 (evalSOps (runSem m g n).2.2 es)

/-- Lift any pure/trap `SemDsl.SemWP` rule into `SemBWP` in zero steps. -/
theorem SemBWP.of_semWP {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {Post : α → Nat → ESt → Prop}
    (h : SemWP V g gVal n es m Post) :
    SemBWP mem sponge CallOk V g gVal n es m Post :=
  ⟨fun hlen hg hgVal hAg hSt _ => h.hold hlen hg hgVal hAg hSt⟩

theorem SemBWP.pure {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {a : α} {Post : α → Nat → ESt → Prop}
    (h : es.vals.length = n → Agree V es → es.status = 0#64 → Post a n es) :
    SemBWP mem sponge CallOk V g gVal n es (Pure.pure a) Post :=
  SemBWP.of_semWP (SemWP.pure h)

theorem SemBWP.weaken {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {P Q : α → Nat → ESt → Prop}
    (hm : SemBWP mem sponge CallOk V g gVal n es m P)
    (himp : ∀ a n' es', n ≤ n' → P a n' es' → Q a n' es') :
    SemBWP mem sponge CallOk V g gVal n es m Q := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  have hle : n ≤ (runSem m g n).2.1 := ((m g).wf n 0 []).2.2.2.2.1
  exact himp _ _ _ hle (hm.hold hlen hg hgVal hAg hSt hLog)⟩

/-- **Compositional Monadic Step Rule (`SemBWP.step`)** with automatic backward `EnvLogOk` propagation! -/
theorem SemBWP.step {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {m : SemM α} {k : α → SemM β}
    {P : α → Nat → ESt → Prop} {Goal : β → Nat → ESt → Prop}
    (hm : SemBWP mem sponge CallOk V g gVal n es₀ m P)
    (hk : ∀ a n₁ es₁, n ≤ n₁ → P a n₁ es₁ →
      SemBWP mem sponge CallOk V g gVal n₁ es₁ (k a) Goal) :
    SemBWP mem sponge CallOk V g gVal n es₀ (m >>= k) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  have hbind := runSem_bind m k g n
  dsimp only at hbind ⊢
  rw [hbind]
  dsimp only
  rw [evalSOps_append]
  intro hAg₂ hSt₂ hLog₂
  let r1 := runSem m g n
  let es₁ := evalSOps r1.2.2 es₀
  let r2 := runSem (k r1.1) g r1.2.1
  have hm_wf := (m g).wf n 0 []
  dsimp only at hm_wf
  have hle₁ : n ≤ r1.2.1 := hm_wf.2.2.2.2.1
  have hlen₁ : es₁.vals.length = r1.2.1 := hm_wf.2.2.2.2.2.2 es₀ hlen₀
  have hk_wf := (k r1.1 g).wf r1.2.1 0 []
  dsimp only at hk_wf
  have hk_nof : ∀ op ∈ r2.2.2, op.noField = true := fun op hop =>
    hk_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext₁₂ : es₁.Extends (evalSOps r2.2.2 es₁) := evalSOps_extends r2.2.2 es₁ hk_nof
  have hlog₁₂ := evalSOps_log_extends r2.2.2 es₁ hk_nof
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₁₂ hAg₂
  have hSt₁ : es₁.status = 0#64 := evalSOps_status_zero r2.2.2 es₁ hSt₂
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends hlog₁₂ hLog₂
  have hPa : P r1.1 r1.2.1 es₁ := hm.hold hlen₀ hg₀ hgVal hAg₁ hSt₁ hLog₁
  have hg₁ : g.id < r1.2.1 := Nat.lt_of_lt_of_le hg₀ hle₁
  exact (hk r1.1 r1.2.1 es₁ hle₁ hPa).hold hlen₁ hg₁ hgVal hAg₂ hSt₂ hLog₂⟩

theorem bwp_withGuard_tail {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α : Type} {body : SemM α} {Goal : α → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemBWP mem sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemBWP mem sponge CallOk V g gVal n es₀ (withGuard cond body) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  let mAnd : SemM (W .mask) := emitW .mask (.and g.id cond.id)
  let kBody : W .mask → SemM α := fun g' => fun _ => body g'
  have hEq : runSem (withGuard cond body) g n = runSem (mAnd >>= kBody) g n := rfl
  rw [hEq, runSem_bind]
  dsimp only
  rw [evalSOps_append]
  intro hAg₁ hSt₁ hLog₁
  let rAnd := runSem mAnd g n
  let es_g := evalSOps rAnd.2.2 es₀
  let rB := runSem (kBody rAnd.1) g rAnd.2.1
  have hAnd_wp := wp_andW (V := V) (g := g) (gVal := gVal) (es := es₀) hg₀ hcond
  have hB_wf := (body rAnd.1).wf rAnd.2.1 0 []
  dsimp only at hB_wf
  have hB_nof : ∀ op ∈ rB.2.2, op.noField = true := fun op hop =>
    hB_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext : es_g.Extends (evalSOps rB.2.2 es_g) := evalSOps_extends rB.2.2 es_g hB_nof
  have hAg_g : Agree V es_g := Agree.of_extends hext hAg₁
  have hSt_g : es_g.status = 0#64 := evalSOps_status_zero rB.2.2 es_g hSt₁
  obtain ⟨hn₀, hg'_lt, _, hvg'⟩ := hAnd_wp.hold hlen₀ hg₀ hgVal hAg_g hSt_g
  change V rAnd.1.id = V g.id &&& V cond.id at hvg'
  have hlen_g : es_g.vals.length = rAnd.2.1 := ((mAnd g).wf n 0 []).2.2.2.2.2.2 es₀ hlen₀
  have hg'Bit : (V rAnd.1.id).getLsbD 0 = (gVal && (V cond.id).getLsbD 0) := by
    rw [hvg', BitVec.getLsbD_and, hgVal]
  exact (hbody rAnd.1 rAnd.2.1 es_g hn₀ hg'_lt).hold hlen_g hg'_lt hg'Bit hAg₁ hSt₁ hLog₁⟩

theorem bwp_withGuard_bind {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {body : SemM α} {k : α → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemBWP mem sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        SemBWP mem sponge CallOk V g gVal n₁ es₁ (k a) Goal)) :
    SemBWP mem sponge CallOk V g gVal n es₀ (withGuard cond body >>= k) Goal :=
  (bwp_withGuard_tail hcond hbody).step fun _ _ _ _ hwp => hwp

theorem bwp_whenW_tail {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {body : SemM Unit} {Goal : Unit → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemBWP mem sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemBWP mem sponge CallOk V g gVal n es₀ (whenW cond body) Goal :=
  bwp_withGuard_tail hcond hbody

theorem bwp_whenW_bind {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {β : Type} {body : SemM Unit} {k : Unit → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemBWP mem sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        SemBWP mem sponge CallOk V g gVal n₁ es₁ (k a) Goal)) :
    SemBWP mem sponge CallOk V g gVal n es₀ (whenW cond body >>= k) Goal :=
  bwp_withGuard_bind hcond hbody

/-! ### Direct Relational Effect Rules in `SemBWP` (Zero Manual Log Threading!) -/

/-- Direct heap `consReadW` rule: binds `(V out.1.id, V out.2.id) = mem (V p.id)` directly! -/
theorem bwp_consReadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .consPtr} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (consReadW p) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true → V out.1.id = (mem (V p.id)).1 ∧ V out.2.id = (mem (V p.id)).2) ∧
      (gVal = false → V out.1.id = 0#64 ∧ V out.2.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', h1, h2, hT, hF⟩ := (wp_consReadW hp).hold hlen hg hgVal hAg hSt
  refine ⟨hn', h1, h2, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨hlogEq, hv1, hv2⟩ := hT hgT
  have hmem : (.read (V p.id), es.reply) ∈ (evalSOps (runSem (consReadW p) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hrep : es.reply = [(mem (V p.id)).1, (mem (V p.id)).2] := (hLog _ hmem).1
  rw [hrep] at hv1 hv2
  exact ⟨hv1, hv2⟩⟩

/-- Direct certified table read rule (`readCertifiedPtrW`): automatically gives `idx < cnt` and
`(V out.1.id, V out.2.id) = mem (V arrBase.id + V idx.id)`! -/
theorem bwp_readCertifiedPtrW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {arrBase idx cnt : W .u64}
    (hb : arrBase.id < n) (hi : idx.id < n) (hc : cnt.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readCertifiedPtrW arrBase idx cnt) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true →
        (V idx.id).toNat < (V cnt.id).toNat ∧
        V out.1.id = (mem (V arrBase.id + V idx.id)).1 ∧
        V out.2.id = (mem (V arrBase.id + V idx.id)).2) ∧
      (gVal = false → V out.1.id = 0#64 ∧ V out.2.id = 0#64)) := by
  unfold readCertifiedPtrW
  apply (SemBWP.of_semWP (wp_requireLtW hi hc)).step; intro _ n₁ _ hle₁ ⟨hn₁, _, hlt⟩
  apply (SemBWP.of_semWP (wp_addW (Nat.lt_of_lt_of_le hb hle₁) (Nat.lt_of_lt_of_le hi hle₁))).step
  intro addr n₂ _ _ ⟨hn₂, haddr, _, hvaddr⟩
  refine (bwp_consReadW (p := addr.toConsPtr) haddr).weaken fun out n₃ _ _ ⟨hn₃, ho1, ho2, hT, hF⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ (Nat.lt_trans hn₂ hn₃), ho1, ho2, fun hgT => ?_, hF⟩
  obtain ⟨hv1, hv2⟩ := hT hgT
  change V out.1.id = (mem (V addr.id)).1 at hv1
  change V out.2.id = (mem (V addr.id)).2 at hv2
  rw [hvaddr] at hv1 hv2
  exact ⟨hlt hgT, hv1, hv2⟩

/-- Direct heap `consAllocW` rule: binds `mem (V out.id) = (V f.id, V s.id)` directly! -/
theorem bwp_consAllocW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {f s : W .u64} (hf : f.id < n) (hs : s.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (consAllocW f s) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true → mem (V out.id) = (V f.id, V s.id)) ∧
      (gVal = false → V out.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', ho, hT, hF⟩ := (wp_consAllocW hf hs).hold hlen hg hgVal hAg hSt
  refine ⟨hn', ho, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨hlogEq, hv⟩ := hT hgT
  have hmem : (.alloc [(V f.id, V s.id)], es.reply) ∈ (evalSOps (runSem (consAllocW f s) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨p, hrp, hcell⟩ := (hLog _ hmem).1
  have hc0 := hcell 0 (V f.id, V s.id) rfl
  simp only [BitVec.xor_zero] at hc0
  rw [hrp] at hv
  simp only [List.getD_cons_zero] at hv
  rwa [hv]⟩

/-- Direct 4-word `hashReadW` rule: binds all 4 words from `mem p` and `mem (p ^^^ 1)` directly! -/
theorem bwp_hashReadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .hashPtr} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hashReadW p) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        V out.1.id = (mem (V p.id)).1 ∧
        V out.2.1.id = (mem (V p.id)).2 ∧
        V out.2.2.1.id = (mem (V p.id ^^^ 1#64)).1 ∧
        V out.2.2.2.id = (mem (V p.id ^^^ 1#64)).2) ∧
      (gVal = false →
        V out.1.id = 0#64 ∧ V out.2.1.id = 0#64 ∧ V out.2.2.1.id = 0#64 ∧ V out.2.2.2.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', h0, h1, h2, h3, hT, hF⟩ := (wp_hashReadW hp).hold hlen hg hgVal hAg hSt
  refine ⟨hn', h0, h1, h2, h3, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r0, r1, hlogEq, v0, v1, v2, v3⟩ := hT hgT
  have hm0 : (.read (V p.id), r0) ∈ (evalSOps (runSem (hashReadW p) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hm1 : (.read (V p.id ^^^ 1#64), r1) ∈ (evalSOps (runSem (hashReadW p) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr0 : r0 = [(mem (V p.id)).1, (mem (V p.id)).2] := (hLog _ hm0).1
  have hr1 : r1 = [(mem (V p.id ^^^ 1#64)).1, (mem (V p.id ^^^ 1#64)).2] := (hLog _ hm1).1
  rw [hr0] at v0 v1
  rw [hr1] at v2 v3
  exact ⟨v0, v1, v2, v3⟩⟩

/-- Direct 4-word `hashAllocW` rule: binds `mem p` and `mem (p ^^^ 1)` directly! -/
theorem bwp_hashAllocW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {v0 v1 v2 v3 : W .u64}
    (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hashAllocW v0 v1 v2 v3) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        mem (V out.id) = (V v0.id, V v1.id) ∧
        mem (V out.id ^^^ 1#64) = (V v2.id, V v3.id)) ∧
      (gVal = false → V out.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', ho, hT, hF⟩ := (wp_hashAllocW h0 h1 h2 h3).hold hlen hg hgVal hAg hSt
  refine ⟨hn', ho, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨hlogEq, hv⟩ := hT hgT
  have hmem : (.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)], es.reply) ∈
      (evalSOps (runSem (hashAllocW v0 v1 v2 v3) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨p, hrp, hcells⟩ := (hLog _ hmem).1
  have hc0 := hcells 0 (V v0.id, V v1.id) rfl
  have hc1 := hcells 1 (V v2.id, V v3.id) rfl
  simp only [BitVec.xor_zero] at hc0
  rw [hrp] at hv
  simp only [List.getD_cons_zero] at hv
  rw [← hv] at hc0 hc1
  exact ⟨hc0, hc1⟩⟩

/-- Direct 8-word sponge rule (`hash8W`): binds `sponge [w0..w7, out0..out3]` directly! -/
theorem bwp_hash8W {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {w0 w1 w2 w3 w4 w5 w6 w7 : W .u64}
    (h0 : w0.id < n) (h1 : w1.id < n) (h2 : w2.id < n) (h3 : w3.id < n)
    (h4 : w4.id < n) (h5 : w5.id < n) (h6 : w6.id < n) (h7 : w7.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (hash8W w0 w1 w2 w3 w4 w5 w6 w7) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        sponge ([V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] ++
          [V out.1.id, V out.2.1.id, V out.2.2.1.id, V out.2.2.2.id]))) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', o0, o1, o2, o3, hT, _⟩ := (wp_hash8W h0 h1 h2 h3 h4 h5 h6 h7).hold hlen hg hgVal hAg hSt
  refine ⟨hn', o0, o1, o2, o3, fun hgT => ?_⟩
  obtain ⟨hlogEq, v0, v1, v2, v3⟩ := hT hgT
  have hmem : (.hash [V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] 4, es.reply) ∈
      (evalSOps (runSem (hash8W w0 w1 w2 w3 w4 w5 w6 w7) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  rw [v0, v1, v2, v3]
  exact replyOk_hash4 (hLog _ hmem).1⟩

/-- Direct cross-region `callW` rule: discharges callee `CallOk` (`Contracts`) automatically! -/
theorem bwp_callW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (callW callee a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        CallOk ⟨V callee.id, V a0.id, V a1.id, es.fuel, V ret.id, es'.fuel, 0#64,
          carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', hret, hT, hF⟩ := (wp_callW hk h0 h1 hc).hold hlen hg hgVal hAg hSt
  refine ⟨hn', hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlogEq, hvret, hfuel, hst0⟩ := hT hgT
  let qr : Query × Reply :=
    (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)
  have hmem : qr ∈ (evalSOps (runSem (callW callee a0 a1 carry) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hcall := (hLog qr hmem).2 _ rfl
  simpa only [qr, callRec, ← hvret, ← hfuel, hst0] using hcall⟩

/-- Direct adjacent/loop `callNextW` rule: discharges inductive loop contract `CallOk` automatically! -/
theorem bwp_callNextW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (callNextW callee a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        CallOk ⟨V callee.id, V a0.id, V a1.id, es.fuel, V ret.id, es'.fuel, 0#64,
          carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', hret, hT, hF⟩ := (wp_callNextW hk h0 h1 hc).hold hlen hg hgVal hAg hSt
  refine ⟨hn', hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlogEq, hvret, hfuel, hst0⟩ := hT hgT
  let qr : Query × Reply :=
    (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)
  have hmem : qr ∈ (evalSOps (runSem (callNextW callee a0 a1 carry) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hcall := (hLog qr hmem).2 _ rfl
  simpa only [qr, callRec, ← hvret, ← hfuel, hst0] using hcall⟩

/-- Direct row-0 anchored `callRow0W` rule: discharges `CallOk` on `BitVec.ofNat 64 src`! -/
theorem bwp_callRow0W {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {src : Nat} {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (callRow0W src a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        CallOk ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, es.fuel, V ret.id, es'.fuel, 0#64,
          carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', hret, hT, hF⟩ := (wp_callRow0W (src := src) h0 h1 hc).hold hlen hg hgVal hAg hSt
  refine ⟨hn', hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlogEq, hvret, hfuel, hst0⟩ := hT hgT
  let qr : Query × Reply :=
    (.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)
  have hmem : qr ∈ (evalSOps (runSem (callRow0W src a0 a1 carry) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hcall := (hLog qr hmem).2 _ rfl
  simpa only [qr, callRec, ← hvret, ← hfuel, hst0] using hcall⟩

/-- Direct outlined cold-arm `outlineCallW` rule in `SemBWP`. -/
theorem bwp_outlined_call {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (arm : OutlinedArm) {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (outlineCallW arm a0 a1 carry) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ fIn : BitVec 64,
          CallOk ⟨BitVec.ofNat 64 arm.regionId, V a0.id, V a1.id, fIn, V ret.id, es'.fuel, 0#64,
            carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  obtain ⟨hn', hret, hT, hF⟩ := (wp_outlined_call arm h0 h1 hc).hold hlen hg hgVal hAg hSt
  refine ⟨hn', hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlogEq, hvret, hfuel, hst0⟩ := hT hgT
  let qr : Query × Reply :=
    (.call (BitVec.ofNat 64 arm.regionId) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r)
  have hmem : qr ∈ (evalSOps (runSem (outlineCallW arm a0 a1 carry) g n).2.2 es).log := by
    rw [hlogEq]; exact List.mem_append_right _ List.mem_cons_self
  have hcall := (hLog qr hmem).2 _ rfl
  exact ⟨es.fuel, by simpa only [qr, callRec, ← hvret, ← hfuel, hst0] using hcall⟩⟩

/-! ### `sem_bvcgen` Automated Tactic Over `SemBWP` -/

section SemBvcgenElab
open Lean Meta Elab Tactic

/-- Discharge wire-index bounds across any concrete `carry : List (W .u64)` list (`[]`, `[x]`, `[x, y, ...]`). -/
elab "sem_bcarry_bounds" : tactic => do
  evalTactic (← `(tactic| intro __w __hmem))
  evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, or_false] at __hmem))
  evalTactic (← `(tactic| (try contradiction)))
  evalTactic (← `(tactic| repeat' (rcases __hmem with __hmem | __hmem)))
  evalTactic (← `(tactic| all_goals (try subst __hmem)))
  evalTactic (← `(tactic| all_goals sem_omega))

elab "sem_bvcgen_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do
    throwError "sem_bvcgen_step: goal is not SemBWP"
  let m := ((tgt.getAppArgs)[9]!).consumeMData
  if m.isLet then
    evalTactic (← `(tactic| dsimp only))
  else if m.isAppOfArity ``Bind.bind 6 then
    let headOp := ((m.getAppArgs)[4]!).consumeMData
    if headOp.isLet then
      evalTactic (← `(tactic| dsimp only))
      return
    match headOp.getAppFn.constName? with
    | some n =>
      if n == ``Bind.bind then
        evalTactic (← `(tactic| rw [sem_bind_assoc]))
      else if n == ``Pure.pure then
        evalTactic (← `(tactic| (rw [sem_pure_bind]; try dsimp only)))
      else if n == ``whenW then
        evalTactic (← `(tactic| refine bwp_whenW_bind (by sem_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine bwp_withGuard_bind (by sem_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``arg0W then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_arg0W _ (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``arg1W then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_arg1W _ (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``carryInW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_carryInW _ _ (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``constW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``constU32W then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_constU32W _)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``trueW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP wp_trueW).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``falseW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP wp_falseW).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``xorW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_xorW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``andW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_andW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``orW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_orW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``notW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_notW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shlW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_shlW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shrW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_shrW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``rotr64W then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_rotr64W (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_addW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_subW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addKW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_addKW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subKW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_subKW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``isZeroW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_isZeroW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``neZeroW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_neZeroW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``bit0W then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_bit0W (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``eqW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_eqW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``ltW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_ltW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``leW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_leW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``muxW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_muxW (by sem_omega) (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``trapWhenW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_trapWhenW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_requireW (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireEqW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_requireEqW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLtW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_requireLtW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLeW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_requireLeW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``extractFieldW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_extractFieldW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``requireZeroFieldW then
        evalTactic (← `(tactic| (refine (SemBWP.of_semWP (wp_requireZeroFieldW (by sem_omega) (by sem_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``hash8W then
        evalTactic (← `(tactic| (refine (bwp_hash8W (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _⟩)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| (refine (bwp_consReadW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``readCertifiedPtrW then
        evalTactic (← `(tactic| (refine (bwp_readCertifiedPtrW (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| (refine (bwp_consAllocW (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``hashReadW then
        evalTactic (← `(tactic| (refine (bwp_hashReadW (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _, _⟩)))
      else if n == ``hashAllocW then
        evalTactic (← `(tactic| (refine (bwp_hashAllocW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callW then
        evalTactic (← `(tactic| (refine (bwp_callW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| (refine (bwp_callNextW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| (refine (bwp_callRow0W (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``outlineCallW then
        evalTactic (← `(tactic| (refine (bwp_outlined_call _ (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else
        throwError s!"sem_bvcgen_step: unhandled head op '{n}'"
    | none => throwError "sem_bvcgen_step: non-constant head op"
  else
    match m.getAppFn.constName? with
    | some n =>
      if n == ``Pure.pure then
        evalTactic (← `(tactic| refine SemBWP.pure (fun _ _ _ => ?_)))
      else if n == ``whenW then
        evalTactic (← `(tactic| refine bwp_whenW_tail (by sem_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``withGuard then
        evalTactic (← `(tactic| refine bwp_withGuard_tail (by sem_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``arg0W then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_arg0W _ (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``arg1W then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_arg1W _ (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``carryInW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_carryInW _ _ (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``constW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_constW _)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``constU32W then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_constU32W _)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``trueW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP wp_trueW).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``falseW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP wp_falseW).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``xorW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_xorW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``andW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_andW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``orW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_orW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``notW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_notW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``shlW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_shlW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``shrW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_shrW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``rotr64W then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_rotr64W (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``addW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_addW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``subW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_subW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``addKW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_addKW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``subKW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_subKW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``isZeroW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_isZeroW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``neZeroW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_neZeroW (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``bit0W then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_bit0W (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``eqW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_eqW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``ltW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_ltW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``leW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_leW (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``muxW then
        evalTactic (← `(tactic| refine (SemBWP.of_semWP (wp_muxW (by sem_omega) (by sem_omega) (by sem_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``consReadW then
        evalTactic (← `(tactic| refine (bwp_consReadW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``readCertifiedPtrW then
        evalTactic (← `(tactic| refine (bwp_readCertifiedPtrW (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``consAllocW then
        evalTactic (← `(tactic| refine (bwp_consAllocW (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``hashReadW then
        evalTactic (← `(tactic| refine (bwp_hashReadW (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _, _⟩ => ?_)))
      else if n == ``hashAllocW then
        evalTactic (← `(tactic| refine (bwp_hashAllocW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``hash8W then
        evalTactic (← `(tactic| refine (bwp_hash8W (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega) (by sem_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _⟩ => ?_)))
      else if n == ``callW then
        evalTactic (← `(tactic| refine (bwp_callW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callNextW then
        evalTactic (← `(tactic| refine (bwp_callNextW (by sem_omega) (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callRow0W then
        evalTactic (← `(tactic| refine (bwp_callRow0W (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``outlineCallW then
        evalTactic (← `(tactic| refine (bwp_outlined_call _ (by sem_omega) (by sem_omega) (by sem_bcarry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else
        throwError s!"sem_bvcgen_step: unhandled tail op '{n}'"
    | none => throwError "sem_bvcgen_step: non-constant tail op"

end SemBvcgenElab

/-- **`sem_bvcgen` Whole-Book Relational Weakest-Precondition Tactic.**
Steps through an entire `SemDsl` region (`SemBWP`), automatically binding heap reads/allocations
to `mem : Heap`, sponge compressions to `sponge : SpongeRel`, and `callW` / `callRow0W` /
`callNextW` / `outlineCallW` subcalls to `BookContracts`! -/
macro "sem_bvcgen" : tactic => `(tactic| (
  try dsimp only [ifW, whenW, outlineElseW, outlineThenW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]
  repeat sem_bvcgen_step
  try simp_all only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    maskOf_getLsbD_zero, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_implies]
))

/-! ## 5. $O(N \log N)$ Binary-Trie `OpsBWPEnv` Engine for Raw Emitted `SemSrc` (`List SOp`) Regions -/

/-- Binary trie mapping SSA `Nat` indices to `BitVec 64` in $O(\log_2 N)$ steps, defaulting to
`0#64` outside populated indices so `EnvMatches` holds unconditionally for ALL `j : Nat`! -/
inductive ValEnv where
  | empty
  | node (val : BitVec 64) (l r : ValEnv)
  deriving DecidableEq, Repr, Inhabited

/-- Dedicated non-`ite` branch selector for `ValEnv` binary-trie traversal so C++ kernel `is_def_eq`
never triggers `ite =?= ite` congruence unfolding against `muxVal64` / `consRead` / `hashRead` wires. -/
@[simp] private def ValEnv.pick {α : Type} : Bool → α → α → α
  | true, x, _ => x
  | false, _, y => y

def ValEnv.get : ValEnv → Nat → BitVec 64
  | .empty, _ => 0#64
  | .node v _ _, 0 => v
  | .node _ l r, i + 1 =>
    ValEnv.pick (decide (i % 2 = 0)) (l.get (i / 2)) (r.get (i / 2))

/-- Purely structural singleton constructor (`fuel ≥ k + 1`) so `ValEnv.set` and `ValEnv.get`
both reduce by pure structural iota-reduction (`rfl` in the kernel, zero `WellFounded.fix`!). -/
def ValEnv.singleton : Nat → Nat → BitVec 64 → ValEnv
  | 0, _, _ => .empty
  | _ + 1, 0, x => .node x .empty .empty
  | fuel + 1, i + 1, x =>
    ValEnv.pick (decide (i % 2 = 0))
      (.node 0#64 (ValEnv.singleton fuel (i / 2) x) .empty)
      (.node 0#64 .empty (ValEnv.singleton fuel (i / 2) x))

def ValEnv.set : ValEnv → Nat → BitVec 64 → ValEnv
  | .empty, k, x => ValEnv.singleton (k + 1) k x
  | .node _ l r, 0, x => .node x l r
  | .node v l r, i + 1, x =>
    ValEnv.pick (decide (i % 2 = 0)) (.node v (l.set (i / 2) x) r) (.node v l (r.set (i / 2) x))

private theorem ValEnv.get_singleton_self :
    ∀ (fuel k : Nat) (x : BitVec 64), k < fuel → (ValEnv.singleton fuel k x).get k = x
  | 0, _, _, h => nomatch h
  | _ + 1, 0, _, _ => rfl
  | fuel + 1, i + 1, x, h => by
    have hlt : i / 2 < fuel := by omega
    by_cases hp : i % 2 = 0 <;> simp [ValEnv.singleton, ValEnv.get, hp, get_singleton_self fuel (i / 2) x hlt]

private theorem ValEnv.get_singleton_ne :
    ∀ (fuel k j : Nat) (x : BitVec 64), j ≠ k → (ValEnv.singleton fuel k x).get j = 0#64
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, 0, _, hne => absurd rfl hne
  | _ + 1, 0, j' + 1, _, _ => by by_cases hp : j' % 2 = 0 <;> simp [ValEnv.singleton, ValEnv.get, hp]
  | _ + 1, i + 1, 0, _, _ => by by_cases hp : i % 2 = 0 <;> simp [ValEnv.singleton, ValEnv.get, hp]
  | fuel + 1, i + 1, j' + 1, x, hne => by
    by_cases hpar : j' % 2 = i % 2
    · have hdiv : j' / 2 ≠ i / 2 := by omega
      by_cases hi : i % 2 = 0 <;>
        simp [ValEnv.singleton, ValEnv.get, hpar, hi, get_singleton_ne fuel (i / 2) (j' / 2) x hdiv]
    · by_cases hi : i % 2 = 0 <;> by_cases hj : j' % 2 = 0 <;>
        first | omega | simp [ValEnv.singleton, ValEnv.get, hi, hj]

theorem ValEnv.get_set_self : ∀ (t : ValEnv) (k : Nat) (x : BitVec 64), (t.set k x).get k = x
  | .empty, k, x => ValEnv.get_singleton_self (k + 1) k x (Nat.lt_succ_self k)
  | .node _ _ _, 0, _ => rfl
  | .node _ l r, i + 1, x => by
    by_cases hi : i % 2 = 0 <;> simp [ValEnv.set, ValEnv.get, hi, get_set_self _ (i / 2) x]

theorem ValEnv.get_set_ne :
    ∀ (t : ValEnv) (k j : Nat) (x : BitVec 64), j ≠ k → (t.set k x).get j = t.get j
  | .empty, k, j, x, hne => ValEnv.get_singleton_ne (k + 1) k j x hne
  | .node _ _ _, 0, 0, _, hne => absurd rfl hne
  | .node _ _ _, 0, _ + 1, _, _ => rfl
  | .node _ _ _, i + 1, 0, _, _ => by by_cases hi : i % 2 = 0 <;> simp [ValEnv.set, ValEnv.get, hi]
  | .node _ l r, i + 1, j' + 1, x, hne => by
    by_cases hpar : j' % 2 = i % 2
    · have hdiv : j' / 2 ≠ i / 2 := by omega
      by_cases hi : i % 2 = 0 <;>
        simp [ValEnv.set, ValEnv.get, hpar, hi, get_set_ne _ (i / 2) (j' / 2) x hdiv]
    · by_cases hi : i % 2 = 0 <;> by_cases hj : j' % 2 = 0 <;>
        first | omega | simp [ValEnv.set, ValEnv.get, hi, hj]

theorem ValEnv.get_empty (k : Nat) : ValEnv.empty.get k = 0#64 := rfl

theorem ValEnv.get_node_zero (v : BitVec 64) (l r : ValEnv) :
    (ValEnv.node v l r).get 0 = v := rfl

theorem ValEnv.get_node_left (v : BitVec 64) (l r : ValEnv) (m : Nat) (x : BitVec 64)
    (h : l.get m = x) : (ValEnv.node v l r).get (2 * m + 1) = x := by
  have hdiv : (2 * m) / 2 = m := by omega
  simp [ValEnv.get, hdiv, h]

theorem ValEnv.get_node_right (v : BitVec 64) (l r : ValEnv) (m : Nat) (x : BitVec 64)
    (h : r.get m = x) : (ValEnv.node v l r).get (2 * m + 2) = x := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [ValEnv.get, hdiv, h]

theorem ValEnv.map_get_nil (t : ValEnv) : ([] : List Nat).map t.get = [] := rfl

theorem ValEnv.map_get_cons (t : ValEnv) (k : Nat) (ks : List Nat)
    (v : BitVec 64) (vs : List (BitVec 64)) (hv : t.get k = v) (hvs : ks.map t.get = vs) :
    (k :: ks).map t.get = v :: vs := by
  simp [hv, hvs]

/-- Total SSA equivalence between `t : ValEnv` and `vals : List (BitVec 64)`. -/
def EnvMatches (t : ValEnv) (vals : List (BitVec 64)) : Prop :=
  ∀ j : Nat, t.get j = vals.getD j 0#64

theorem envMatches_empty : EnvMatches .empty [] := fun _ => rfl

theorem envMatches_push {t : ValEnv} {vals : List (BitVec 64)} {n : Nat}
    (hlen : vals.length = n) (h : EnvMatches t vals) (x : BitVec 64) :
    EnvMatches (t.set n x) (vals ++ [x]) := by
  intro j
  by_cases heq : j = n
  · subst heq
    rw [ValEnv.get_set_self, ← hlen]
    simp [List.getD_eq_getElem?_getD]
  · rw [ValEnv.get_set_ne _ _ _ _ heq]
    by_cases hlt : j < n
    · rw [h j]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
    · have hge1 : vals.length ≤ j := by omega
      have hge2 : (vals ++ [x]).length ≤ j := by simp [hlen]; omega
      have h1 : vals.getD j 0#64 = 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1]
      have h2 : (vals ++ [x]).getD j 0#64 = 0#64 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2]
      rw [h j, h1, h2]

def ValEnv.ofList (xs : List (BitVec 64)) : ValEnv :=
  (xs.zipIdx).foldl (fun acc (v, idx) => acc.set idx v) .empty

theorem envMatches_ofList (xs : List (BitVec 64)) : EnvMatches (ValEnv.ofList xs) xs := by
  suffices ∀ (ys pre : List (BitVec 64)) (t : ValEnv),
      EnvMatches t pre →
      EnvMatches ((ys.zipIdx pre.length).foldl (fun acc (v, idx) => acc.set idx v) t) (pre ++ ys) by
    simpa only [ValEnv.ofList, List.nil_append, List.length_nil] using this xs [] .empty envMatches_empty
  intro ys
  induction ys with
  | nil => intro pre t h; simpa
  | cons y ys ih =>
    intro pre t h
    simp only [List.zipIdx_cons, List.foldl_cons]
    have h1 : EnvMatches (t.set pre.length y) (pre ++ [y]) := envMatches_push rfl h y
    have hlen : (pre ++ [y]).length = pre.length + 1 := by simp
    rw [← hlen, show pre ++ y :: ys = (pre ++ [y]) ++ ys by simp]
    exact ih (pre ++ [y]) (t.set pre.length y) h1

/-- **CPS Symbolic Execution Predicate Over `List SOp` (`OpsBWPEnv`).**
Requires ZERO `< n` index bound side-conditions (`0` `omega` calls per instruction!). -/
def OpsBWPEnv (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (ops : List SOp) (t : ValEnv) (n : Nat) (fuel : BitVec 64)
    (Post : ValEnv → BitVec 64 → Prop) : Prop :=
  ∀ (es : ESt),
    es.vals.length = n →
    EnvMatches t es.vals →
    es.fuel = fuel →
    (evalSOps ops es).status = 0#64 →
    (∀ qr ∈ (evalSOps ops es).log, EnvLogOk mem sponge CallOk qr) →
    ∃ tF : ValEnv, EnvMatches tF (evalSOps ops es).vals ∧ Post tF (evalSOps ops es).fuel

theorem opsBWPEnv_nil {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    (h : Post t fuel) :
    OpsBWPEnv mem sponge CallOk [] t n fuel Post :=
  fun _ _ hEnv hFuel _ _ => ⟨t, hEnv, hFuel ▸ h⟩

private theorem opsBWPEnv_push1 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {op : SOp} {ops : List SOp} {t : ValEnv} {n : Nat} {fuel : BitVec 64}
    {Post : ValEnv → BitVec 64 → Prop}
    (x : BitVec 64)
    (hop : ∀ es : ESt, EnvMatches t es.vals → es.status = 0#64 →
      estep es op = es.push x)
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n x) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (op :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es op (evalSOps_status_zero ops (estep es op) hSt)
  have heq := hop es hEnv hSt₀
  simp only [evalSOps_cons, heq] at hSt hLog ⊢
  exact hk (es.push x)
    (by simp [ESt.push, ESt.pushAll, hlen])
    (envMatches_push hlen hEnv x)
    hFuel hSt hLog

theorem opsBWPEnv_const {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {c : BitVec 64} {ops : List SOp} {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n c) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.const c :: ops) t n fuel Post :=
  opsBWPEnv_push1 c (fun _ _ _ => rfl) hk

theorem opsBWPEnv_xor {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (va ^^^ vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.xor a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (va ^^^ vb) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_not {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (~~~va)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.not a :: ops) t n fuel Post :=
  opsBWPEnv_push1 (~~~va) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    simp only [estep, ea]) hk

theorem opsBWPEnv_and {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (va &&& vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.and a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (va &&& vb) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_or {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (va ||| vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.or a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (va ||| vb) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_shift {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {sh : ShiftOp} {va : BitVec 64} (ha : t.get a = va)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (sh.eval va)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.shift a sh :: ops) t n fuel Post :=
  opsBWPEnv_push1 (sh.eval va) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    simp only [estep, ea]) hk

theorem opsBWPEnv_add {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (va + vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.add a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (va + vb) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_sub {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (va - vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.sub a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (va - vb) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_ltu {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (maskOf (decide (va.toNat < vb.toNat)))) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.ltu a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (maskOf (decide (va.toNat < vb.toNat))) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, ea, eb]) hk

theorem opsBWPEnv_isZero {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (maskOf (decide (va = 0#64)))) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.isZero a :: ops) t n fuel Post :=
  opsBWPEnv_push1 (maskOf (decide (va = 0#64))) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    simp only [estep, ea]) hk

theorem opsBWPEnv_neZero {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (maskOf (decide (va ≠ 0#64)))) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.neZero a :: ops) t n fuel Post :=
  opsBWPEnv_push1 (maskOf (decide (va ≠ 0#64))) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    simp only [estep, ea]) hk

theorem opsBWPEnv_bit0 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (maskOf (va.getLsbD 0))) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.bit0 a :: ops) t n fuel Post :=
  opsBWPEnv_push1 (maskOf (va.getLsbD 0)) (fun es hEnv _ => by
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    simp only [estep, ea]) hk

theorem opsBWPEnv_mux {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {m a b : Nat} {vm va vb : BitVec 64}
    (hm : t.get m = vm) (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk : OpsBWPEnv mem sponge CallOk ops (t.set n (if vm.getLsbD 0 then va else vb)) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.mux m a b :: ops) t n fuel Post :=
  opsBWPEnv_push1 (if vm.getLsbD 0 then va else vb) (fun es hEnv _ => by
    have em : es.v m = vm := by rw [ESt.v, ← hEnv m, hm]
    have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
    have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
    simp only [estep, em, ea, eb]) hk

theorem opsBWPEnv_mul {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb)
    {ops : List SOp}
    (hk :
      let lo := BitVec.ofNat 64 (va.toNat * vb.toNat)
      let hi := BitVec.ofNat 64 (va.toNat * vb.toNat / 2 ^ 64)
      OpsBWPEnv mem sponge CallOk ops ((t.set n lo).set (n + 1) hi) (n + 2) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.mul a b :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  let lo := BitVec.ofNat 64 (va.toNat * vb.toNat)
  let hi := BitVec.ofNat 64 (va.toNat * vb.toNat / 2 ^ 64)
  have ea : es.v a = va := by rw [ESt.v, ← hEnv a, ha]
  have eb : es.v b = vb := by rw [ESt.v, ← hEnv b, hb]
  have heq : estep es (.mul a b) = (es.push lo).push hi := by
    simp [estep, ESt.push, ESt.pushAll, ea, eb, lo, hi, List.append_assoc]
  simp only [evalSOps_cons, heq] at hSt hLog ⊢
  have hE1 : EnvMatches (t.set n lo) (es.vals ++ [lo]) := envMatches_push hlen hEnv lo
  have hE2 : EnvMatches ((t.set n lo).set (n + 1) hi) ((es.vals ++ [lo]) ++ [hi]) :=
    envMatches_push (by simp [hlen]) hE1 hi
  exact hk ((es.push lo).push hi) (by simp [ESt.push, ESt.pushAll, hlen]) hE2 hFuel hSt hLog

theorem opsBWPEnv_trap {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : Nat} {vc : BitVec 64} (hc : t.get c = vc)
    {ops : List SOp}
    (hk : vc.getLsbD 0 = false → OpsBWPEnv mem sponge CallOk ops t n fuel Post) :
    OpsBWPEnv mem sponge CallOk (.trap c :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₁ : (estep es (.trap c)).status = 0#64 := evalSOps_status_zero ops _ hSt
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.trap c) hSt₁
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hruns : es.runs (es.v c) = false := by
    cases hr : es.runs (es.v c)
    · rfl
    · simp [estep, trapOp, hr] at hSt₁
  have hbit : vc.getLsbD 0 = false := by
    unfold ESt.runs at hruns
    rw [hvc] at hruns
    simp only [hSt₀, decide_true, Bool.true_and] at hruns
    exact hruns
  have heq : estep es (.trap c) = es := by simp [estep, trapOp, hruns]
  simp only [evalSOps_cons, heq] at hSt hLog ⊢
  exact (hk hbit) es hlen hEnv hFuel hSt hLog

theorem opsBWPEnv_consRead {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk :
      let r0 := if vc.getLsbD 0 then (mem vp).1 else 0#64
      let r1 := if vc.getLsbD 0 then (mem vp).2 else 0#64
      OpsBWPEnv mem sponge CallOk ops ((t.set n r0).set (n + 1) r1) (n + 2) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.consRead c p :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es (.consRead c p) (evalSOps_status_zero ops _ hSt)
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hvp : es.v p = vp := by rw [ESt.v, ← hEnv p, hp]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  let r0 := if vc.getLsbD 0 then (mem vp).1 else 0#64
  let r1 := if vc.getLsbD 0 then (mem vp).2 else 0#64
  let es₁ := estep es (.consRead c p)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  have hvals : es₁.vals = (es.vals ++ [r0]) ++ [r1] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, r0, r1]; rw [hb]; simp [estep, readOp, hrF, ESt.pushAll, List.append_assoc]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      have hmem : (.read vp, es.reply) ∈ es₁.log := by
        simp [es₁, estep, readOp, hrT, hvp, ESt.pushAll, ESt.ask]
      have hrep : es.reply = [(mem vp).1, (mem vp).2] := (hLog₁ _ hmem).1
      dsimp only [es₁, r0, r1]; rw [hb]; simp [estep, readOp, hrT, hrep, ESt.pushAll, ESt.ask, List.append_assoc]
  have hfuel₁ : es₁.fuel = fuel := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      simp [es₁, estep, readOp, hrF, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      simp [es₁, estep, readOp, hrT, ESt.pushAll, ESt.ask, hFuel]
  have hE1 : EnvMatches (t.set n r0) (es.vals ++ [r0]) := envMatches_push hlen hEnv r0
  have hE2 : EnvMatches ((t.set n r0).set (n + 1) r1) es₁.vals := by
    rw [hvals]; exact envMatches_push (by simp [hlen]) hE1 r1
  exact hk es₁ (by rw [hvals]; simp [hlen]) hE2 hfuel₁ hSt hLog

theorem opsBWPEnv_hashRead {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk :
      let r0 := if vc.getLsbD 0 then (mem vp).1 else 0#64
      let r1 := if vc.getLsbD 0 then (mem vp).2 else 0#64
      let r2 := if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).1 else 0#64
      let r3 := if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).2 else 0#64
      OpsBWPEnv mem sponge CallOk ops
        ((((t.set n r0).set (n + 1) r1).set (n + 2) r2).set (n + 3) r3) (n + 4) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.hashRead c p :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es (.hashRead c p) (evalSOps_status_zero ops _ hSt)
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hvp : es.v p = vp := by rw [ESt.v, ← hEnv p, hp]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  let r0 := if vc.getLsbD 0 then (mem vp).1 else 0#64
  let r1 := if vc.getLsbD 0 then (mem vp).2 else 0#64
  let r2 := if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).1 else 0#64
  let r3 := if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).2 else 0#64
  let es₁ := estep es (.hashRead c p)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  have hvals : es₁.vals = (((es.vals ++ [r0]) ++ [r1]) ++ [r2]) ++ [r3] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, r0, r1, r2, r3]; rw [hb]
      simp [estep, hashReadOp, hrF, ESt.pushAll, List.cons_append, List.nil_append, List.append_assoc]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      let e1 := es.ask (.read vp)
      have hm0 : (.read vp, es.reply) ∈ es₁.log := by
        simp [es₁, estep, hashReadOp, hrT, hvp, ESt.pushAll, ESt.ask, List.append_assoc]
      have hm1 : (.read (vp ^^^ 1#64), e1.reply) ∈ es₁.log := by
        simp [es₁, e1, estep, hashReadOp, hrT, hvp, ESt.pushAll, ESt.ask, List.append_assoc]
      have hr0 : es.reply = [(mem vp).1, (mem vp).2] := (hLog₁ _ hm0).1
      have hr1 : e1.reply = [(mem (vp ^^^ 1#64)).1, (mem (vp ^^^ 1#64)).2] := (hLog₁ _ hm1).1
      have hvals_raw : es₁.vals = es.vals ++ [es.reply.getD 0 0#64, es.reply.getD 1 0#64,
          e1.reply.getD 0 0#64, e1.reply.getD 1 0#64] := by
        simp only [es₁, e1, estep, hashReadOp, hrT, ↓reduceIte, hvp, ESt.pushAll]; rfl
      rw [hvals_raw, hr0, hr1]
      dsimp only [r0, r1, r2, r3]
      rw [hb]
      simp [List.cons_append, List.nil_append, List.append_assoc]
  have hfuel₁ : es₁.fuel = fuel := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      simp [es₁, estep, hashReadOp, hrF, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      simp [es₁, estep, hashReadOp, hrT, ESt.pushAll, ESt.ask, hFuel]
  have hE1 := envMatches_push hlen hEnv r0
  have hlen1 : (es.vals ++ [r0]).length = n + 1 := by
    rw [List.length_append, List.length_singleton, hlen]
  have hlen2 : ((es.vals ++ [r0]) ++ [r1]).length = n + 2 := by
    rw [List.length_append, List.length_singleton, hlen1]
  have hlen3 : (((es.vals ++ [r0]) ++ [r1]) ++ [r2]).length = n + 3 := by
    rw [List.length_append, List.length_singleton, hlen2]
  have hlen4 : ((((es.vals ++ [r0]) ++ [r1]) ++ [r2]) ++ [r3]).length = n + 4 := by
    rw [List.length_append, List.length_singleton, hlen3]
  have hE2 := envMatches_push hlen1 hE1 r1
  have hE3 := envMatches_push hlen2 hE2 r2
  have hE4 : EnvMatches ((((t.set n r0).set (n + 1) r1).set (n + 2) r2).set (n + 3) r3) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen3 hE3 r3
  exact hk es₁ (by rw [hvals]; exact hlen4) hE4 hfuel₁ hSt hLog

theorem opsBWPEnv_consAlloc {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c f s : Nat} {vc vf vs : BitVec 64}
    (hc : t.get c = vc) (hf : t.get f = vf) (hs : t.get s = vs)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ ptr : BitVec 64,
      (vc.getLsbD 0 = true → mem ptr = (vf, vs)) →
      (vc.getLsbD 0 = false → ptr = 0#64) →
      OpsBWPEnv mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.consAlloc c f s :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es (.consAlloc c f s) (evalSOps_status_zero ops _ hSt)
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hvf : es.v f = vf := by rw [ESt.v, ← hEnv f, hf]
  have hvs : es.v s = vs := by rw [ESt.v, ← hEnv s, hs]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  let es₁ := estep es (.consAlloc c f s)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  let ptr := if vc.getLsbD 0 then es.reply.getD 0 0#64 else 0#64
  have hvals : es₁.vals = es.vals ++ [ptr] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, ptr]; rw [hb]; simp [estep, allocOp, hrF, ESt.push, ESt.pushAll]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, ptr]; rw [hb]; simp [estep, allocOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hfuel₁ : es₁.fuel = fuel := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      simp [es₁, estep, allocOp, hrF, ESt.push, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      simp [es₁, estep, allocOp, hrT, ESt.push, ESt.pushAll, ESt.ask, hFuel]
  have hT : vc.getLsbD 0 = true → mem ptr = (vf, vs) := by
    intro hb
    have hrT : es.runs (es.v c) = true := hruns.trans hb
    have hm : (.alloc [(vf, vs)], es.reply) ∈ es₁.log := by
      simp [es₁, estep, allocOp, hrT, hvf, hvs, ESt.push, ESt.pushAll, ESt.ask]
    obtain ⟨p, hrp, hcells⟩ := (hLog₁ _ hm).1
    have hc0 := hcells 0 (vf, vs) rfl
    simp only [BitVec.xor_zero] at hc0
    dsimp only [ptr]; rw [hb, hrp]; simpa using hc0
  have hF : vc.getLsbD 0 = false → ptr = 0#64 := fun hb => by dsimp only [ptr]; rw [hb]; simp
  have hE1 : EnvMatches (t.set n ptr) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen hEnv ptr
  exact hk ptr hT hF es₁ (by rw [hvals]; simp [hlen]) hE1 hfuel₁ hSt hLog

theorem opsBWPEnv_hashAlloc {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c v0 v1 v2 v3 : Nat} {vc vv0 vv1 vv2 vv3 : BitVec 64}
    (hc : t.get c = vc) (h0 : t.get v0 = vv0) (h1 : t.get v1 = vv1)
    (h2 : t.get v2 = vv2) (h3 : t.get v3 = vv3)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ ptr : BitVec 64,
      (vc.getLsbD 0 = true → mem ptr = (vv0, vv1) ∧ mem (ptr ^^^ 1#64) = (vv2, vv3)) →
      (vc.getLsbD 0 = false → ptr = 0#64) →
      OpsBWPEnv mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.hashAlloc c v0 v1 v2 v3 :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es (.hashAlloc c v0 v1 v2 v3) (evalSOps_status_zero ops _ hSt)
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hv0 : es.v v0 = vv0 := by rw [ESt.v, ← hEnv v0, h0]
  have hv1 : es.v v1 = vv1 := by rw [ESt.v, ← hEnv v1, h1]
  have hv2 : es.v v2 = vv2 := by rw [ESt.v, ← hEnv v2, h2]
  have hv3 : es.v v3 = vv3 := by rw [ESt.v, ← hEnv v3, h3]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  let es₁ := estep es (.hashAlloc c v0 v1 v2 v3)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  let ptr := if vc.getLsbD 0 then es.reply.getD 0 0#64 else 0#64
  have hvals : es₁.vals = es.vals ++ [ptr] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, ptr]; rw [hb]; simp [estep, allocOp, hrF, ESt.push, ESt.pushAll]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, ptr]; rw [hb]; simp [estep, allocOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hfuel₁ : es₁.fuel = fuel := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      simp [es₁, estep, allocOp, hrF, ESt.push, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      simp [es₁, estep, allocOp, hrT, ESt.push, ESt.pushAll, ESt.ask, hFuel]
  have hT : vc.getLsbD 0 = true → mem ptr = (vv0, vv1) ∧ mem (ptr ^^^ 1#64) = (vv2, vv3) := by
    intro hb
    have hrT : es.runs (es.v c) = true := hruns.trans hb
    have hm : (.alloc [(vv0, vv1), (vv2, vv3)], es.reply) ∈ es₁.log := by
      simp [es₁, estep, allocOp, hrT, hv0, hv1, hv2, hv3, ESt.push, ESt.pushAll, ESt.ask]
    obtain ⟨p, hrp, hcells⟩ := (hLog₁ _ hm).1
    have hc0 := hcells 0 (vv0, vv1) rfl
    have hc1 := hcells 1 (vv2, vv3) rfl
    simp only [BitVec.xor_zero] at hc0
    have hptr : ptr = p := by dsimp only [ptr]; rw [hb, hrp]; rfl
    rw [hptr]; exact ⟨hc0, hc1⟩
  have hF : vc.getLsbD 0 = false → ptr = 0#64 := fun hb => by dsimp only [ptr]; rw [hb]; simp
  have hE1 : EnvMatches (t.set n ptr) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen hEnv ptr
  exact hk ptr hT hF es₁ (by rw [hvals]; simp [hlen]) hE1 hfuel₁ hSt hLog

theorem opsBWPEnv_hash {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : Nat} {ins : List Nat} {vc : BitVec 64} {vins : List (BitVec 64)}
    (hc : t.get c = vc) (hins : ins.map t.get = vins)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ o0 o1 o2 o3 : BitVec 64,
      (vc.getLsbD 0 = true → sponge (vins ++ [o0, o1, o2, o3])) →
      (vc.getLsbD 0 = false → o0 = 0#64 ∧ o1 = 0#64 ∧ o2 = 0#64 ∧ o3 = 0#64) →
      OpsBWPEnv mem sponge CallOk ops
        ((((t.set n o0).set (n + 1) o1).set (n + 2) o2).set (n + 3) o3) (n + 4) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.hash c ins :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hSt₀ : es.status = 0#64 :=
    estep_status_zero es (.hash c ins) (evalSOps_status_zero ops _ hSt)
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hmap : ins.map es.v = vins := by
    rw [← hins]; apply List.map_congr_left; intro i _; rw [ESt.v, ← hEnv i]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  let es₁ := estep es (.hash c ins)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  let o0 := if vc.getLsbD 0 then es.reply.getD 0 0#64 else 0#64
  let o1 := if vc.getLsbD 0 then es.reply.getD 1 0#64 else 0#64
  let o2 := if vc.getLsbD 0 then es.reply.getD 2 0#64 else 0#64
  let o3 := if vc.getLsbD 0 then es.reply.getD 3 0#64 else 0#64
  have hvals : es₁.vals = (((es.vals ++ [o0]) ++ [o1]) ++ [o2]) ++ [o3] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, o0, o1, o2, o3]; rw [hb]
      simp [estep, hashOp, hrF, ESt.pushAll, List.cons_append, List.nil_append, List.append_assoc]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      have hvals_raw : es₁.vals = es.vals ++ [es.reply.getD 0 0#64, es.reply.getD 1 0#64,
          es.reply.getD 2 0#64, es.reply.getD 3 0#64] := by
        simp only [es₁, estep, hashOp, hrT, ↓reduceIte, ESt.pushAll]; rfl
      rw [hvals_raw]
      dsimp only [o0, o1, o2, o3]
      rw [hb]
      simp [List.cons_append, List.nil_append, List.append_assoc]
  have hfuel₁ : es₁.fuel = fuel := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      simp [es₁, estep, hashOp, hrF, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      simp [es₁, estep, hashOp, hrT, ESt.pushAll, ESt.ask, hFuel]
  have hT : vc.getLsbD 0 = true → sponge (vins ++ [o0, o1, o2, o3]) := by
    intro hb
    have hrT : es.runs (es.v c) = true := hruns.trans hb
    have hm : (.hash vins 4, es.reply) ∈ es₁.log := by
      simp [es₁, estep, hashOp, hrT, hmap, ESt.pushAll, ESt.ask]
    have h4 := replyOk_hash4 (hLog₁ _ hm).1
    dsimp only [o0, o1, o2, o3]
    simp only [hb, ↓reduceIte]
    exact h4
  have hF : vc.getLsbD 0 = false → o0 = 0#64 ∧ o1 = 0#64 ∧ o2 = 0#64 ∧ o3 = 0#64 :=
    fun hb => by dsimp only [o0, o1, o2, o3]; rw [hb]; simp
  have hE1 := envMatches_push hlen hEnv o0
  have hlen1 : (es.vals ++ [o0]).length = n + 1 := by
    rw [List.length_append, List.length_singleton, hlen]
  have hlen2 : ((es.vals ++ [o0]) ++ [o1]).length = n + 2 := by
    rw [List.length_append, List.length_singleton, hlen1]
  have hlen3 : (((es.vals ++ [o0]) ++ [o1]) ++ [o2]).length = n + 3 := by
    rw [List.length_append, List.length_singleton, hlen2]
  have hlen4 : ((((es.vals ++ [o0]) ++ [o1]) ++ [o2]) ++ [o3]).length = n + 4 := by
    rw [List.length_append, List.length_singleton, hlen3]
  have hE2 := envMatches_push hlen1 hE1 o1
  have hE3 := envMatches_push hlen2 hE2 o2
  have hE4 : EnvMatches ((((t.set n o0).set (n + 1) o1).set (n + 2) o2).set (n + 3) o3) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen3 hE3 o3
  exact hk o0 o1 o2 o3 hT hF es₁ (by rw [hvals]; exact hlen4) hE4 hfuel₁ hSt hLog

theorem opsBWPEnv_call {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c k a0 a1 : Nat} {cs : List Nat} {adj : Bool}
    {vc vk va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (hkId : t.get k = vk) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ ret fuel' : BitVec 64,
      (vc.getLsbD 0 = true → CallOk ⟨vk, va0, va1, fuel, ret, fuel', 0#64, vcs⟩) →
      (vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel) →
      OpsBWPEnv mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWPEnv mem sponge CallOk (.call c k a0 a1 cs adj :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  let es₁ := estep es (.call c k a0 a1 cs adj)
  have hSt₁ : es₁.status = 0#64 := evalSOps_status_zero ops es₁ hSt
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.call c k a0 a1 cs adj) hSt₁
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hvk : es.v k = vk := by rw [ESt.v, ← hEnv k, hkId]
  have hva0 : es.v a0 = va0 := by rw [ESt.v, ← hEnv a0, h0]
  have hva1 : es.v a1 = va1 := by rw [ESt.v, ← hEnv a1, h1]
  have hmap : cs.map es.v = vcs := by
    rw [← hcs]; apply List.map_congr_left; intro i _; rw [ESt.v, ← hEnv i]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  let ret := if vc.getLsbD 0 then es.reply.getD 0 0#64 else 0#64
  let fuel' := if vc.getLsbD 0 then es.reply.getD 1 0#64 else fuel
  have hvals : es₁.vals = es.vals ++ [ret] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, ret]; rw [hb]; simp [estep, callOp, hrF, ESt.push, ESt.pushAll]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, ret]; rw [hb]; simp [estep, callOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hfuel₁ : es₁.fuel = fuel' := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, fuel']; rw [hb]; simp [estep, callOp, hrF, ESt.push, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, fuel']; rw [hb]; simp [estep, callOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hT : vc.getLsbD 0 = true → CallOk ⟨vk, va0, va1, fuel, ret, fuel', 0#64, vcs⟩ := by
    intro hb
    have hrT : es.runs (es.v c) = true := hruns.trans hb
    have hrepSt : es.reply.getD 2 0#64 = 0#64 := by
      change es₁.status = 0#64 at hSt₁
      dsimp only [es₁, estep, callOp] at hSt₁
      rw [hrT, ite_eq_left rfl] at hSt₁
      exact hSt₁
    have hm : (.call vk va0 va1 fuel vcs, es.reply) ∈ es₁.log := by
      simp [es₁, estep, callOp, hrT, hvk, hva0, hva1, hmap, hFuel, ESt.push, ESt.pushAll, ESt.ask]
    have hcall := (hLog₁ _ hm).2 _ rfl
    dsimp only [callRec] at hcall
    have hretEq : ret = es.reply.getD 0 0#64 := by dsimp only [ret]; rw [ite_eq_left hb]
    have hfuEq : fuel' = es.reply.getD 1 0#64 := by dsimp only [fuel']; rw [ite_eq_left hb]
    rw [hrepSt] at hcall
    rw [hretEq, hfuEq]
    exact hcall
  have hF : vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel :=
    fun hb => ⟨by dsimp only [ret]; rw [hb]; simp, by dsimp only [fuel']; rw [hb]; simp⟩
  have hE1 : EnvMatches (t.set n ret) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen hEnv ret
  exact hk ret fuel' hT hF es₁ (by rw [hvals]; simp [hlen]) hE1 hfuel₁ hSt hLog

theorem opsBWPEnv_callRow0 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c src a0 a1 : Nat} {cs : List Nat}
    {vc va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ ret fuel' : BitVec 64,
      (vc.getLsbD 0 = true → CallOk ⟨BitVec.ofNat 64 src, va0, va1, fuel, ret, fuel', 0#64, vcs⟩) →
      (vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel) →
      OpsBWPEnv mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWPEnv mem sponge CallOk (.callRow0 c src a0 a1 cs :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  let es₁ := estep es (.callRow0 c src a0 a1 cs)
  have hSt₁ : es₁.status = 0#64 := evalSOps_status_zero ops es₁ hSt
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.callRow0 c src a0 a1 cs) hSt₁
  have hvc : es.v c = vc := by rw [ESt.v, ← hEnv c, hc]
  have hva0 : es.v a0 = va0 := by rw [ESt.v, ← hEnv a0, h0]
  have hva1 : es.v a1 = va1 := by rw [ESt.v, ← hEnv a1, h1]
  have hmap : cs.map es.v = vcs := by
    rw [← hcs]; apply List.map_congr_left; intro i _; rw [ESt.v, ← hEnv i]
  have hruns : es.runs (es.v c) = vc.getLsbD 0 := by
    unfold ESt.runs; rw [hvc]; simp [hSt₀]
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  let ret := if vc.getLsbD 0 then es.reply.getD 0 0#64 else 0#64
  let fuel' := if vc.getLsbD 0 then es.reply.getD 1 0#64 else fuel
  have hvals : es₁.vals = es.vals ++ [ret] := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, ret]; rw [hb]; simp [estep, callOp, hrF, ESt.push, ESt.pushAll]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, ret]; rw [hb]; simp [estep, callOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hfuel₁ : es₁.fuel = fuel' := by
    cases hb : vc.getLsbD 0
    · have hrF : es.runs (es.v c) = false := hruns.trans hb
      dsimp only [es₁, fuel']; rw [hb]; simp [estep, callOp, hrF, ESt.push, ESt.pushAll, hFuel]
    · have hrT : es.runs (es.v c) = true := hruns.trans hb
      dsimp only [es₁, fuel']; rw [hb]; simp [estep, callOp, hrT, ESt.push, ESt.pushAll, ESt.ask]
  have hT : vc.getLsbD 0 = true →
      CallOk ⟨BitVec.ofNat 64 src, va0, va1, fuel, ret, fuel', 0#64, vcs⟩ := by
    intro hb
    have hrT : es.runs (es.v c) = true := hruns.trans hb
    have hrepSt : es.reply.getD 2 0#64 = 0#64 := by
      change es₁.status = 0#64 at hSt₁
      dsimp only [es₁, estep, callOp] at hSt₁
      rw [hrT, ite_eq_left rfl] at hSt₁
      exact hSt₁
    have hm : (.call (BitVec.ofNat 64 src) va0 va1 fuel vcs, es.reply) ∈ es₁.log := by
      simp [es₁, estep, callOp, hrT, hva0, hva1, hmap, hFuel, ESt.push, ESt.pushAll, ESt.ask]
    have hcall := (hLog₁ _ hm).2 _ rfl
    dsimp only [callRec] at hcall
    have hretEq : ret = es.reply.getD 0 0#64 := by dsimp only [ret]; rw [ite_eq_left hb]
    have hfuEq : fuel' = es.reply.getD 1 0#64 := by dsimp only [fuel']; rw [ite_eq_left hb]
    rw [hrepSt] at hcall
    rw [hretEq, hfuEq]
    exact hcall
  have hF : vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel :=
    fun hb => ⟨by dsimp only [ret]; rw [hb]; simp, by dsimp only [fuel']; rw [hb]; simp⟩
  have hE1 : EnvMatches (t.set n ret) es₁.vals := by
    rw [hvals]; exact envMatches_push hlen hEnv ret
  exact hk ret fuel' hT hF es₁ (by rw [hvals]; simp [hlen]) hE1 hfuel₁ hSt hLog

/-- `t` with the words `xs` written from position `n` on. -/
def ValEnv.setList : ValEnv → Nat → List (BitVec 64) → ValEnv
  | t, _, [] => t
  | t, n, x :: xs => ValEnv.setList (t.set n x) (n + 1) xs

theorem envMatches_pushList : ∀ (xs : List (BitVec 64)) {t : ValEnv} {vals : List (BitVec 64)} {n : Nat},
    vals.length = n → EnvMatches t vals → EnvMatches (t.setList n xs) (vals ++ xs)
  | [], _, _, _, _, h => by simpa [ValEnv.setList] using h
  | x :: xs, t, vals, n, hlen, h => by
    have h1 := envMatches_push hlen h x
    have hlen1 : (vals ++ [x]).length = n + 1 := by simp [hlen]
    have h2 := envMatches_pushList xs hlen1 h1
    simpa only [ValEnv.setList, List.append_assoc, List.singleton_append] using h2

/-- **A hosted circuit.** `.block c ins` is asked in every lane whatever the status, and its
`c.val.outputWords` words are those of a satisfying assignment `v` of `c.val` whose input words are
the values `vins` of `ins` (`ReplyOk`'s `.block` case). -/
theorem opsBWPEnv_block {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : HostedCircuit} {ins : List Nat} {vins : List (BitVec 64)}
    (hins : ins.map t.get = vins)
    {ops : List SOp} (hNoF : ∀ op ∈ ops, op.noField = true)
    (hk : ∀ outs : List (BitVec 64),
      (∃ v, c.val.Sat v ∧ (∀ i < c.val.inputWords, v i = vins.getD i 0#64) ∧
        outs = (List.range c.val.outputWords).map fun j => v (c.val.outputOffset + j)) →
      OpsBWPEnv mem sponge CallOk ops (t.setList n outs) (n + c.val.outputWords) fuel Post) :
    OpsBWPEnv mem sponge CallOk (.block c ins :: ops) t n fuel Post := by
  intro es hlen hEnv hFuel hSt hLog
  have hmap : ins.map es.v = vins := by
    rw [← hins]; apply List.map_congr_left; intro i _; rw [ESt.v, ← hEnv i]
  let qins := (List.range c.val.inputWords).map fun i => (ins.map es.v).getD i 0#64
  let es₁ := estep es (.block c ins)
  have hLog₁ : ∀ qr ∈ es₁.log, EnvLogOk mem sponge CallOk qr :=
    envLogOk_of_log_extends (evalSOps_log_extends ops es₁ hNoF) hLog
  have hm : (Query.block c.val qins, es.reply) ∈ es₁.log := by
    simp [es₁, qins, estep, blockOp, ESt.pushAll, ESt.ask]
  obtain ⟨v, hsat, hin, hrep⟩ := (hLog₁ _ hm).1
  let outs := (List.range c.val.outputWords).map fun j => v (c.val.outputOffset + j)
  have hvals : es₁.vals = es.vals ++ outs := by
    change es.vals ++ (List.range c.val.outputWords).map (fun i => es.reply.getD i 0#64) = _
    rw [hrep, range_map_getD]
  have hfuel₁ : es₁.fuel = fuel := by simp [es₁, estep, blockOp, ESt.pushAll, ESt.ask, hFuel]
  have hin' : ∀ i < c.val.inputWords, v i = vins.getD i 0#64 := by
    intro i hi
    rw [hin i hi, ← hmap]
    simp [qins, List.getD_eq_getElem?_getD, hi]
  exact hk outs ⟨v, hsat, hin', rfl⟩ es₁ (by rw [hvals]; simp [outs, hlen])
    (by rw [hvals]; exact envMatches_pushList outs hlen hEnv) hfuel₁ hSt hLog

/-- Bridge from `OpsBWPEnv` directly to `evalSrc` for any word-only `SemSrc`! -/
theorem evalSrc_of_opsBWPEnv (src : SemSrc) (hNoF : ∀ op ∈ src.ops, op.noField = true)
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply)
    (Spec : BitVec 64 → Prop)
    (hwp : OpsBWPEnv mem sponge CallOk src.ops
      (ValEnv.ofList ([a0, a1] ++ cs)) (2 + cs.length) (fuelIn - BitVec.ofNat 64 src.cost)
      (fun tF _ => Spec (tF.get src.ret)))
    (hok : (evalSrc src a0 a1 fuelIn cs rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge CallOk qr) :
    Spec (evalSrc src a0 a1 fuelIn cs rs).ret := by
  let es₀ := einit src a0 a1 fuelIn cs rs
  have heval : (src.ops.foldl estepX (es₀, [])).1 = evalSOps src.ops es₀ :=
    congrArg Prod.fst (foldl_estepX_eq_evalSOps src.ops hNoF es₀)
  have hStF : (evalSOps src.ops es₀).status = 0#64 := by
    unfold evalSrc at hok; dsimp only at hok; rwa [heval] at hok
  have hLogF : ∀ qr ∈ (evalSOps src.ops es₀).log, EnvLogOk mem sponge CallOk qr := by
    unfold evalSrc at hlog; dsimp only at hlog; rwa [heval] at hlog
  have hlen₀ : es₀.vals.length = 2 + cs.length := by simp [es₀, einit]; omega
  obtain ⟨tF, hEnvF, hSpec⟩ := hwp es₀ hlen₀ (envMatches_ofList ([a0, a1] ++ cs)) rfl hStF hLogF
  have hret : (evalSrc src a0 a1 fuelIn cs rs).ret = tF.get src.ret := by
    change (if (src.ops.foldl estepX (es₀, [])).1.status = 0#64
      then (src.ops.foldl estepX (es₀, [])).1.v src.ret else 0#64) = tF.get src.ret
    rw [heval, hStF, ite_eq_left rfl, ESt.v, ← hEnvF src.ret]
  rwa [hret]

/-! ### `OpsBWP` & `sop_bvcgen` Automated `MetaM` Symbolic Execution Tactic for `SP` / `SemSrc` -/

/-- `OpsBWP` threads `ops.all SOp.noField = true` automatically in $O(1)$ per step, eliminating
per-step `noField` proof obligations during `sop_bvcgen`. -/
def OpsBWP (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (ops : List SOp) (t : ValEnv) (n : Nat) (fuel : BitVec 64)
    (Post : ValEnv → BitVec 64 → Prop) : Prop :=
  ops.all SOp.noField = true →
  OpsBWPEnv mem sponge CallOk ops t n fuel Post

private theorem tail_noField_of_cons {op : SOp} {ops : List SOp}
    (h : (op :: ops).all SOp.noField = true) :
    ops.all SOp.noField = true ∧ (∀ u ∈ ops, u.noField = true) := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  exact ⟨h.2, List.all_eq_true.mp h.2⟩

theorem opsBWP_nil {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    (h : Post t fuel) : OpsBWP mem sponge CallOk [] t n fuel Post :=
  fun _ => opsBWPEnv_nil h

theorem opsBWP_const {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : BitVec 64} {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n c) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.const c :: ops) t n fuel Post :=
  fun h => opsBWPEnv_const (hk (tail_noField_of_cons h).1)

theorem opsBWP_xor {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (va ^^^ vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.xor a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_xor ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_not {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (~~~va)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.not a :: ops) t n fuel Post :=
  fun h => opsBWPEnv_not ha (hk (tail_noField_of_cons h).1)

theorem opsBWP_and {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (va &&& vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.and a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_and ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_or {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (va ||| vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.or a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_or ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_shift {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {sh : ShiftOp} {va : BitVec 64} (ha : t.get a = va) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (sh.eval va)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.shift a sh :: ops) t n fuel Post :=
  fun h => opsBWPEnv_shift ha (hk (tail_noField_of_cons h).1)

theorem opsBWP_add {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (va + vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.add a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_add ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_sub {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (va - vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.sub a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_sub ha hb (hk (tail_noField_of_cons h).1)

@[reducible] def ltuMask64 (a b : BitVec 64) : BitVec 64 :=
  maskOf (decide (a.toNat < b.toNat))

@[reducible] def isZeroMask64 (a : BitVec 64) : BitVec 64 :=
  maskOf (decide (a = 0#64))

@[reducible] def neZeroMask64 (a : BitVec 64) : BitVec 64 :=
  maskOf (decide (a ≠ 0#64))

@[reducible] def muxVal64 (m a b : BitVec 64) : BitVec 64 :=
  if m.getLsbD 0 then a else b

theorem opsBWP_ltu {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (ltuMask64 va vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.ltu a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_ltu ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_isZero {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (isZeroMask64 va)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.isZero a :: ops) t n fuel Post :=
  fun h => opsBWPEnv_isZero ha (hk (tail_noField_of_cons h).1)

theorem opsBWP_neZero {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (neZeroMask64 va)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.neZero a :: ops) t n fuel Post :=
  fun h => opsBWPEnv_neZero ha (hk (tail_noField_of_cons h).1)

theorem opsBWP_bit0 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a : Nat} {va : BitVec 64} (ha : t.get a = va) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (maskOf (va.getLsbD 0))) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.bit0 a :: ops) t n fuel Post :=
  fun h => opsBWPEnv_bit0 ha (hk (tail_noField_of_cons h).1)

theorem opsBWP_mux {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {m a b : Nat} {vm va vb : BitVec 64}
    (hm : t.get m = vm) (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops (t.set n (muxVal64 vm va vb)) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.mux m a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_mux hm ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_mul {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {a b : Nat} {va vb : BitVec 64} (ha : t.get a = va) (hb : t.get b = vb) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops
      ((t.set n (BitVec.ofNat 64 (va.toNat * vb.toNat))).set (n + 1)
        (BitVec.ofNat 64 (va.toNat * vb.toNat / 2 ^ 64))) (n + 2) fuel Post) :
    OpsBWP mem sponge CallOk (.mul a b :: ops) t n fuel Post :=
  fun h => opsBWPEnv_mul ha hb (hk (tail_noField_of_cons h).1)

theorem opsBWP_trap {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : Nat} {vc : BitVec 64} (hc : t.get c = vc) {ops : List SOp}
    (hk : vc.getLsbD 0 = false → OpsBWP mem sponge CallOk ops t n fuel Post) :
    OpsBWP mem sponge CallOk (.trap c :: ops) t n fuel Post :=
  fun h => opsBWPEnv_trap hc fun hbit => hk hbit (tail_noField_of_cons h).1

theorem opsBWP_consRead {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops
      ((t.set n (if vc.getLsbD 0 then (mem vp).1 else 0#64)).set (n + 1)
        (if vc.getLsbD 0 then (mem vp).2 else 0#64)) (n + 2) fuel Post) :
    OpsBWP mem sponge CallOk (.consRead c p :: ops) t n fuel Post :=
  fun h =>
    let ⟨h1, h2⟩ := tail_noField_of_cons h
    opsBWPEnv_consRead hc hp h2 (hk h1)

theorem opsBWP_consRead_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp)
    (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops
      ((t.set n (mem vp).1).set (n + 1) (mem vp).2) (n + 2) fuel Post) :
    OpsBWP mem sponge CallOk (.consRead c p :: ops) t n fuel Post := by
  refine opsBWP_consRead hc hp ?_
  simpa only [hOn, ↓reduceIte] using hk

theorem opsBWP_hashRead {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops
      ((((t.set n (if vc.getLsbD 0 then (mem vp).1 else 0#64)).set (n + 1)
          (if vc.getLsbD 0 then (mem vp).2 else 0#64)).set (n + 2)
          (if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).1 else 0#64)).set (n + 3)
          (if vc.getLsbD 0 then (mem (vp ^^^ 1#64)).2 else 0#64)) (n + 4) fuel Post) :
    OpsBWP mem sponge CallOk (.hashRead c p :: ops) t n fuel Post :=
  fun h =>
    let ⟨h1, h2⟩ := tail_noField_of_cons h
    opsBWPEnv_hashRead hc hp h2 (hk h1)

theorem opsBWP_hashRead_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c p : Nat} {vc vp : BitVec 64} (hc : t.get c = vc) (hp : t.get p = vp)
    (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : OpsBWP mem sponge CallOk ops
      ((((t.set n (mem vp).1).set (n + 1) (mem vp).2).set (n + 2)
          (mem (vp ^^^ 1#64)).1).set (n + 3) (mem (vp ^^^ 1#64)).2) (n + 4) fuel Post) :
    OpsBWP mem sponge CallOk (.hashRead c p :: ops) t n fuel Post := by
  refine opsBWP_hashRead hc hp ?_
  simpa only [hOn, ↓reduceIte] using hk

theorem opsBWP_consAlloc {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c f s : Nat} {vc vf vs : BitVec 64}
    (hc : t.get c = vc) (hf : t.get f = vf) (hs : t.get s = vs) {ops : List SOp}
    (hk : ∀ ptr : BitVec 64,
      (vc.getLsbD 0 = true → mem ptr = (vf, vs)) →
      (vc.getLsbD 0 = false → ptr = 0#64) →
      OpsBWP mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.consAlloc c f s :: ops) t n fuel Post :=
  fun h =>
    let ⟨h1, h2⟩ := tail_noField_of_cons h
    opsBWPEnv_consAlloc hc hf hs h2 fun ptr hT hF => hk ptr hT hF h1

theorem opsBWP_consAlloc_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c f s : Nat} {vc vf vs : BitVec 64}
    (hc : t.get c = vc) (hf : t.get f = vf) (hs : t.get s = vs)
    (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : ∀ ptr : BitVec 64, mem ptr = (vf, vs) →
      OpsBWP mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.consAlloc c f s :: ops) t n fuel Post :=
  opsBWP_consAlloc hc hf hs fun ptr hT _ => hk ptr (hT hOn)

theorem opsBWP_hashAlloc {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c v0 v1 v2 v3 : Nat} {vc vv0 vv1 vv2 vv3 : BitVec 64}
    (hc : t.get c = vc) (h0 : t.get v0 = vv0) (h1 : t.get v1 = vv1)
    (h2 : t.get v2 = vv2) (h3 : t.get v3 = vv3) {ops : List SOp}
    (hk : ∀ ptr : BitVec 64,
      (vc.getLsbD 0 = true → mem ptr = (vv0, vv1) ∧ mem (ptr ^^^ 1#64) = (vv2, vv3)) →
      (vc.getLsbD 0 = false → ptr = 0#64) →
      OpsBWP mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.hashAlloc c v0 v1 v2 v3 :: ops) t n fuel Post :=
  fun h =>
    let ⟨hAllTail, hNoFTail⟩ := tail_noField_of_cons h
    opsBWPEnv_hashAlloc hc h0 h1 h2 h3 hNoFTail fun ptr hT hF => hk ptr hT hF hAllTail

theorem opsBWP_hashAlloc_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c v0 v1 v2 v3 : Nat} {vc vv0 vv1 vv2 vv3 : BitVec 64}
    (hc : t.get c = vc) (h0 : t.get v0 = vv0) (h1 : t.get v1 = vv1)
    (h2 : t.get v2 = vv2) (h3 : t.get v3 = vv3)
    (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : ∀ ptr : BitVec 64,
      (mem ptr = (vv0, vv1) ∧ mem (ptr ^^^ 1#64) = (vv2, vv3)) →
      OpsBWP mem sponge CallOk ops (t.set n ptr) (n + 1) fuel Post) :
    OpsBWP mem sponge CallOk (.hashAlloc c v0 v1 v2 v3 :: ops) t n fuel Post :=
  opsBWP_hashAlloc hc h0 h1 h2 h3 fun ptr hT _ => hk ptr (hT hOn)

theorem opsBWP_hash {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : Nat} {ins : List Nat} {vc : BitVec 64} {vins : List (BitVec 64)}
    (hc : t.get c = vc) (hins : ins.map t.get = vins) {ops : List SOp}
    (hk : ∀ o0 o1 o2 o3 : BitVec 64,
      (vc.getLsbD 0 = true → sponge (vins ++ [o0, o1, o2, o3])) →
      (vc.getLsbD 0 = false → o0 = 0#64 ∧ o1 = 0#64 ∧ o2 = 0#64 ∧ o3 = 0#64) →
      OpsBWP mem sponge CallOk ops
        ((((t.set n o0).set (n + 1) o1).set (n + 2) o2).set (n + 3) o3) (n + 4) fuel Post) :
    OpsBWP mem sponge CallOk (.hash c ins :: ops) t n fuel Post :=
  fun h =>
    let ⟨h1, h2⟩ := tail_noField_of_cons h
    opsBWPEnv_hash hc hins h2 fun o0 o1 o2 o3 hT hF => hk o0 o1 o2 o3 hT hF h1

theorem opsBWP_hash_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : Nat} {ins : List Nat} {vc : BitVec 64} {vins : List (BitVec 64)}
    (hc : t.get c = vc) (hins : ins.map t.get = vins)
    (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : ∀ o0 o1 o2 o3 : BitVec 64,
      sponge (vins ++ [o0, o1, o2, o3]) →
      OpsBWP mem sponge CallOk ops
        ((((t.set n o0).set (n + 1) o1).set (n + 2) o2).set (n + 3) o3) (n + 4) fuel Post) :
    OpsBWP mem sponge CallOk (.hash c ins :: ops) t n fuel Post :=
  opsBWP_hash hc hins fun o0 o1 o2 o3 hT _ => hk o0 o1 o2 o3 (hT hOn)

theorem opsBWP_call {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c k a0 a1 : Nat} {cs : List Nat} {adj : Bool}
    {vc vk va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (hkId : t.get k = vk) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs) {ops : List SOp}
    (hk : ∀ ret fuel' : BitVec 64,
      (vc.getLsbD 0 = true → CallOk ⟨vk, va0, va1, fuel, ret, fuel', 0#64, vcs⟩) →
      (vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel) →
      OpsBWP mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWP mem sponge CallOk (.call c k a0 a1 cs adj :: ops) t n fuel Post :=
  fun h =>
    let ⟨hAllTail, hNoFTail⟩ := tail_noField_of_cons h
    opsBWPEnv_call hc hkId h0 h1 hcs hNoFTail fun ret fuel' hT hF => hk ret fuel' hT hF hAllTail

theorem opsBWP_call_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c k a0 a1 : Nat} {cs : List Nat} {adj : Bool}
    {vc vk va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (hkId : t.get k = vk) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs) (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : ∀ ret fuel' : BitVec 64,
      CallOk ⟨vk, va0, va1, fuel, ret, fuel', 0#64, vcs⟩ →
      OpsBWP mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWP mem sponge CallOk (.call c k a0 a1 cs adj :: ops) t n fuel Post :=
  opsBWP_call hc hkId h0 h1 hcs fun ret fuel' hT _ => hk ret fuel' (hT hOn)

theorem opsBWP_callRow0 {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c src a0 a1 : Nat} {cs : List Nat}
    {vc va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs) {ops : List SOp}
    (hk : ∀ ret fuel' : BitVec 64,
      (vc.getLsbD 0 = true → CallOk ⟨BitVec.ofNat 64 src, va0, va1, fuel, ret, fuel', 0#64, vcs⟩) →
      (vc.getLsbD 0 = false → ret = 0#64 ∧ fuel' = fuel) →
      OpsBWP mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWP mem sponge CallOk (.callRow0 c src a0 a1 cs :: ops) t n fuel Post :=
  fun h =>
    let ⟨hAllTail, hNoFTail⟩ := tail_noField_of_cons h
    opsBWPEnv_callRow0 hc h0 h1 hcs hNoFTail fun ret fuel' hT hF => hk ret fuel' hT hF hAllTail

theorem opsBWP_callRow0_on {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c src a0 a1 : Nat} {cs : List Nat}
    {vc va0 va1 : BitVec 64} {vcs : List (BitVec 64)}
    (hc : t.get c = vc) (h0 : t.get a0 = va0) (h1 : t.get a1 = va1)
    (hcs : cs.map t.get = vcs) (hOn : vc.getLsbD 0 = true) {ops : List SOp}
    (hk : ∀ ret fuel' : BitVec 64,
      CallOk ⟨BitVec.ofNat 64 src, va0, va1, fuel, ret, fuel', 0#64, vcs⟩ →
      OpsBWP mem sponge CallOk ops (t.set n ret) (n + 1) fuel' Post) :
    OpsBWP mem sponge CallOk (.callRow0 c src a0 a1 cs :: ops) t n fuel Post :=
  opsBWP_callRow0 hc h0 h1 hcs fun ret fuel' hT _ => hk ret fuel' (hT hOn)

theorem opsBWP_block {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : HostedCircuit} {ins : List Nat} {vins : List (BitVec 64)}
    (hins : ins.map t.get = vins) {ops : List SOp}
    (hk : ∀ outs : List (BitVec 64),
      (∃ v, c.val.Sat v ∧ (∀ i < c.val.inputWords, v i = vins.getD i 0#64) ∧
        outs = (List.range c.val.outputWords).map fun j => v (c.val.outputOffset + j)) →
      OpsBWP mem sponge CallOk ops (t.setList n outs) (n + c.val.outputWords) fuel Post) :
    OpsBWP mem sponge CallOk (.block c ins :: ops) t n fuel Post :=
  fun h =>
    let ⟨h1, h2⟩ := tail_noField_of_cons h
    opsBWPEnv_block hins h2 fun outs hO => hk outs hO h1

/-- `opsBWP_block` with the circuit's assignment `v` as the continuation's variable: the pushed
words are `v (c.val.outputOffset + j)`. The form `sop_bvcgen` uses. -/
theorem opsBWP_block_sat {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {t : ValEnv} {n : Nat} {fuel : BitVec 64} {Post : ValEnv → BitVec 64 → Prop}
    {c : HostedCircuit} {ins : List Nat} {vins : List (BitVec 64)}
    (hins : ins.map t.get = vins) {ops : List SOp}
    (hk : ∀ v : Nat → BitVec 64, c.val.Sat v → (∀ i < c.val.inputWords, v i = vins.getD i 0#64) →
      OpsBWP mem sponge CallOk ops
        (t.setList n ((List.range c.val.outputWords).map fun j => v (c.val.outputOffset + j)))
        (n + c.val.outputWords) fuel Post) :
    OpsBWP mem sponge CallOk (.block c ins :: ops) t n fuel Post :=
  opsBWP_block hins fun _ ⟨v, hs, hi, ho⟩ => ho ▸ hk v hs hi

/-- Mask & trap algebraic simplifications turning raw `SP` `requireEq`, `requireLt`,
`requireWhen`, `requireEqWhen`, and `requireHashEqWhen` hypotheses into pure arithmetic/equality! -/
theorem maskOf_or_maskOf (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by
  cases a <;> cases b <;> decide

theorem maskOf_not_eq (a : Bool) : ~~~(maskOf a) = maskOf (!a) := by
  cases a <;> decide

theorem maskOf_and_val (b : Bool) (x : BitVec 64) : maskOf b &&& x = if b then x else 0#64 := by
  cases b
  · dsimp only [maskOf]; simp
  · dsimp only [maskOf]; exact BitVec.allOnes_and

theorem xor_eq_zero_iff_eq (x y : BitVec 64) : (x ^^^ y = 0#64) ↔ x = y :=
  BitVec.xor_eq_zero_iff

theorem xor_ne_zero_iff_ne (x y : BitVec 64) : (x ^^^ y ≠ 0#64) ↔ x ≠ y :=
  not_congr BitVec.xor_eq_zero_iff

theorem or_eq_zero_iff_and (x y : BitVec 64) : (x ||| y = 0#64) ↔ (x = 0#64 ∧ y = 0#64) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (·.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.2
  · rintro ⟨rfl, rfl⟩; rfl

theorem if_ne_zero_iff (b : Bool) (x : BitVec 64) :
    ((if b then x else 0#64) ≠ 0#64) ↔ (b = true ∧ x ≠ 0#64) := by
  cases b <;> simp

theorem bit0_one64 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
theorem bit0_allOnes64 : (BitVec.allOnes 64).getLsbD 0 = true := by decide
theorem bit0_and_true (a b : BitVec 64) (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (a &&& b).getLsbD 0 = true := by
  rw [BitVec.getLsbD_and, ha, hb]; rfl

/-! ### The literal code of an operation list (`sop_bvcgen (kernel)`)

`sop_bvcgen (kernel)` needs a region's operations with literal arguments. Reading each argument
with its own kernel call re-runs the region's `SP` program up to it, which is quadratic in the
region's size; `SOp.litCode` lists every literal argument of an operation instead, so one kernel
evaluation of `opsLitCode ops` reads them all. -/

/-- A shift operation as numbers: its constructor's index, then its arguments. -/
def _root_.PanZk.Zkvm.WordCompile.ShiftOp.litCode : ShiftOp → List Nat
  | .id => [0]
  | .sll s => [1, s.toNat]
  | .srl s => [2, s.toNat]
  | .sar s => [3, s.toNat]
  | .rotr32 s => [4, s.toNat]
  | .rotr64 s => [5, s.toNat]
  | .sll32 s => [6, s.toNat]
  | .srl32 s => [7, s.toNat]
  | .laneRot32 srcHi dstHi rotr sll1 => [8, srcHi.toNat, dstHi.toNat, rotr.toNat, sll1.toNat]
  | .rsm r a m => [9, r.val, a.val, m.k.val, m.start.val, m.lenm1.val]

/-- A static position as numbers: `0, s` for `shift s`, `1, r` for `row r`. -/
def _root_.PanZk.Zkvm.SemVmRegionsEmit.StaticAt.litCode : StaticAt → List Nat
  | .shift s => [0, s]
  | .row r => [1, r]

/-- A list of numbers, its length first. -/
def natsLitCode (l : List Nat) : List Nat := l.length :: l

/-- An operation as numbers: its constructor's index, then each argument of type `Nat`,
`List Nat` (`natsLitCode`), `Bool`, `BitVec 64` (its value), `ShiftOp` or `StaticAt` in order. A
hosted circuit, a field constant or term list and a public table are not coded: the reader takes
them from the operation itself. -/
def _root_.PanZk.Zkvm.SemVmRegionsEmit.SOp.litCode : SOp → List Nat
  | .const c => [0, c.toNat]
  | .xor a b => [1, a, b]
  | .not a => [2, a]
  | .and a b => [3, a, b]
  | .or a b => [4, a, b]
  | .shift a op => [5, a] ++ op.litCode
  | .add a b => [6, a, b]
  | .sub a b => [7, a, b]
  | .mul a b => [8, a, b]
  | .ltu a b => [9, a, b]
  | .isZero a => [10, a]
  | .neZero a => [11, a]
  | .bit0 a => [12, a]
  | .mux m t f => [13, m, t, f]
  | .trap c => [14, c]
  | .consRead c p => [15, c, p]
  | .consAlloc c f s => [16, c, f, s]
  | .hashRead c p => [17, c, p]
  | .hashAlloc c v0 v1 v2 v3 => [18, c, v0, v1, v2, v3]
  | .hash c ins => [19, c] ++ natsLitCode ins
  | .call c k a0 a1 cs adj => [20, c, k, a0, a1] ++ natsLitCode cs ++ [adj.toNat]
  | .callRow0 c src a0 a1 cs => [21, c, src, a0, a1] ++ natsLitCode cs
  | .hashAl ins nout => [22] ++ natsLitCode ins ++ [nout]
  | .look c src pos a0 a1 cs => [23, c, src] ++ pos.litCode ++ [a0, a1] ++ natsLitCode cs
  | .peek c src pos n => [24, c, src] ++ pos.litCode ++ [n]
  | .tread c key _ pos n => [25, c, key] ++ pos.litCode ++ [n]
  | .extLin _ _ => [26]
  | .extMul a b => [27, a, b]
  | .extFromWords ws => [28] ++ natsLitCode ws
  | .extToWords a => [29, a]
  | .block _ ins => [30] ++ natsLitCode ins
  | .twistRd p cell c a => [31, p.id] ++ natsLitCode p.digits ++ [cell, c, a]
  | .twistWr cell v => [32, cell, v]
  | .reserve n => [33, n]

/-- Numbers below `2 ^ 64` packed into one: the first is the lowest 64-bit limb, and a `1` above
the last marks the end. `0` when some number does not fit. -/
def packLitCode (l : List Nat) : Nat :=
  if l.all (· < 2 ^ 64) then l.foldr (fun x acc => acc * 2 ^ 64 + x) 1 else 0

/-- Every literal argument of an operation list, packed. -/
def opsLitCode (ops : List SOp) : Nat := packLitCode (ops.flatMap SOp.litCode)

section SopBvcgenElab
open Lean Meta Elab Tactic

private partial def evalConcreteNat (e : Expr) : MetaM Nat := do
  let e ← whnf e
  if let some k := e.rawNatLit? then return k
  else if e.isConstOf ``Nat.zero then return 0
  else if e.isAppOfArity ``Nat.succ 1 then return (← evalConcreteNat e.appArg!) + 1
  else
    let eRed ← reduce e (skipTypes := true)
    if let some k := eRed.rawNatLit? then return k
    else throwError s!"sop_bvcgen: expected concrete Nat, got {e}"

private partial def evalConcreteOpList (e : Expr) : MetaM (Array Expr) := do
  let mut cur := e
  let mut out : Array Expr := #[]
  while true do
    cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then
      break
    else if cur.isAppOfArity ``List.cons 3 then
      let args := cur.getAppArgs
      let hd ← whnf args[1]!
      out := out.push hd
      cur := args[2]!
    else
      throwError s!"sop_bvcgen: non-concrete SOp list head {cur}"
  return out

private partial def evalConcreteNatList (e : Expr) : MetaM (Array Nat) := do
  let mut cur := e
  let mut out : Array Nat := #[]
  while true do
    cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then
      break
    else if cur.isAppOfArity ``List.cons 3 then
      let args := cur.getAppArgs
      let hd ← evalConcreteNat args[1]!
      out := out.push hd
      cur := args[2]!
    else
      throwError s!"sop_bvcgen: non-concrete Nat list {cur}"
  return out

private def mkBv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

private def mkListExpr (elemTy : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) elemTy x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) elemTy)

private partial def mkSingletonTrie (fuel k : Nat) (v : Expr) : Expr :=
  match fuel, k with
  | 0, _ => mkConst ``ValEnv.empty
  | _ + 1, 0 => mkApp3 (mkConst ``ValEnv.node) v (mkConst ``ValEnv.empty) (mkConst ``ValEnv.empty)
  | f + 1, i + 1 =>
    let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
    let sub := mkSingletonTrie f (i / 2) v
    if i % 2 == 0 then
      mkApp3 (mkConst ``ValEnv.node) z sub (mkConst ``ValEnv.empty)
    else
      mkApp3 (mkConst ``ValEnv.node) z (mkConst ``ValEnv.empty) sub

/-- Evaluates `ValEnv.set t idx v` directly to a concrete `ValEnv.node` binary trie of depth
$\le \lceil \log_2 N \rceil$ in `MetaM`, keeping every kernel `t.get a = va` and `t.set n v = tNext`
definitional check strictly $O(\log N)$ even on 600+ instruction `SemSrc` regions! -/
private partial def mkSetEnv (t : Expr) (idx : Nat) (v : Expr) : Expr :=
  if t.isConstOf ``ValEnv.empty then
    mkSingletonTrie (idx + 1) idx v
  else if t.isAppOfArity ``ValEnv.node 3 then
    let args := t.getAppArgs
    let curV := args[0]!; let l := args[1]!; let r := args[2]!
    match idx with
    | 0 => mkApp3 (mkConst ``ValEnv.node) v l r
    | i + 1 =>
      if i % 2 == 0 then
        mkApp3 (mkConst ``ValEnv.node) curV (mkSetEnv l (i / 2) v) r
      else
        mkApp3 (mkConst ``ValEnv.node) curV l (mkSetEnv r (i / 2) v)
  else
    mkApp3 (mkConst ``ValEnv.set) t (mkNatLit idx) v

/-- Proves `t.get idx = val` structurally along the concrete `ValEnv.node` trie in $O(\log N)$
steps without ever asking `isDefEq` to compare `ValEnv.get t idx` against a `let`-bound wire
(preventing `zetaDelta` unfolding of arithmetic/SWAR `BitVec` expressions inside `ValEnv.get`
lookups). -/
private partial def mkGetEnvProof (t : Expr) (idx : Nat) (val : Expr) : Expr :=
  if t.isConstOf ``ValEnv.empty then
    mkApp (mkConst ``ValEnv.get_empty) (mkNatLit idx)
  else if t.isAppOfArity ``ValEnv.node 3 then
    let args := t.getAppArgs
    let curV := args[0]!; let l := args[1]!; let r := args[2]!
    match idx with
    | 0 => mkApp3 (mkConst ``ValEnv.get_node_zero) curV l r
    | i + 1 =>
      if i % 2 == 0 then
        mkApp6 (mkConst ``ValEnv.get_node_left) curV l r (mkNatLit (i / 2)) val
          (mkGetEnvProof l (i / 2) val)
      else
        mkApp6 (mkConst ``ValEnv.get_node_right) curV l r (mkNatLit (i / 2)) val
          (mkGetEnvProof r (i / 2) val)
  else
    mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) mkBv64Ty val

private def mkMapGetEnvProof (t : Expr) (ks : Array Nat) (vars : Array Expr) : Expr :=
  let bv64 := mkBv64Ty
  let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
  let rec go (i : Nat) : Expr × Expr × Expr :=
    if h : i < ks.size then
      let k := ks[i]
      let vk := if hk : k < vars.size then vars[k] else z
      let (ksRest, vsRest, pfRest) := go (i + 1)
      let ksE := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit k) ksRest
      let vsE := mkApp3 (mkConst ``List.cons [Level.zero]) bv64 vk vsRest
      let pfK := mkGetEnvProof t k vk
      let pf := mkAppN (mkConst ``ValEnv.map_get_cons) #[t, mkNatLit k, ksRest, vk, vsRest, pfK, pfRest]
      (ksE, vsE, pf)
    else
      (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat),
       mkApp (mkConst ``List.nil [Level.zero]) bv64,
       mkApp (mkConst ``ValEnv.map_get_nil) t)
  (go 0).2.2

private def isMaskLetVar (lctx : LocalContext) (v : Expr) : Bool :=
  if v.isFVar then
    match lctx.find? v.fvarId! with
    | some decl =>
      match decl.value? with
      | some rhs =>
        let fn := rhs.getAppFn
        fn.isConstOf ``isZeroMask64 || fn.isConstOf ``neZeroMask64 ||
          fn.isConstOf ``ltuMask64 || fn.isConstOf ``muxVal64
      | none => false
    | none => false
  else false

/-- `body` under `let` binders for the declarations `ds` (outermost first), abstracted in one
pass. -/
private def wrapLets (ds : Array LocalDecl) (body : Expr) : Expr := Id.run do
  let fvs := ds.map (·.toExpr)
  let mut e := body.abstract fvs
  for j in [:ds.size] do
    let i := ds.size - 1 - j
    let d := ds[i]!
    e := mkLet d.userName (d.type.abstractRange i fvs) (d.value.abstractRange i fvs) e
  return e

/-- A rule applied to all of its arguments, which are given; the kernel checks the application. -/
private def mkAppSome (n : Name) (args : Array (Option Expr)) : MetaM Expr :=
  pure (mkAppN (mkConst n) (args.map fun a => a.getD (mkConst ``Unit.unit)))

/-- The body of `e` under its first `k` binders (`fun` or `let`), with their variables loose. -/
private def peelBinders : Expr → Nat → Expr
  | .lam _ _ b _, k + 1 => peelBinders b k
  | .letE _ _ _ b _, k + 1 => peelBinders b k
  | e, _ => e

private partial def buildOpsBWPProof (topIdx : Nat)
    (mem sponge callOk post : Expr)
    (opsArr : Array Expr) (tailsArr : Array Expr)
    (idx : Nat) (tCur : Expr) (nCur : Nat) (fuelCur : Expr)
    (vars : Array Expr) (trueProofs : FVarIdMap Expr) :
    MetaM (Expr × MVarId × Array LocalDecl) := do
  let bv64 := mkBv64Ty
  if _hDone : idx ≥ opsArr.size then
    -- Base case `ops = []`: create clean final goal with `tCur.get k` replaced by `vars[k]!`!
    let rawGoalTy := (post.beta #[tCur, fuelCur]).headBeta
    let cleanGoalTy ← Core.transform rawGoalTy (pre := fun sub => do
      if sub.isAppOfArity ``ValEnv.get 2 then
        let args := sub.getAppArgs
        if args[0]! == tCur then
          let k ← evalConcreteNat args[1]!
          if hk : k < vars.size then
            return .done vars[k]
      return .continue)
    let mvar ← mkFreshExprSyntheticOpaqueMVar cleanGoalTy (tag := `sop_post)
    -- The goal is stated in the context of every value and hypothesis the operations introduced.
    -- Abstract them from it once here, so that the binders each operation's step closes over
    -- the proof below it meet a metavariable of the tactic's own context and no step reverts
    -- the goal's whole context again.
    let xs := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.index ≥ topIdx && !d.isImplementationDetail then acc.push d.toExpr else acc
    let closed ← mkLambdaFVars xs mvar (usedLetOnly := false)
    let goalPf := (peelBinders closed xs.size).instantiateRev xs
    let pf := mkAppN (mkConst ``opsBWP_nil) #[mem, sponge, callOk, tCur, mkNatLit nCur, fuelCur, post, goalPf]
    return (pf, mvar.mvarId!, #[])
  else
    let op := opsArr[idx]!
    let tailList := tailsArr[idx]!
    let fn := op.getAppFn
    let args := op.getAppArgs
    let getVar (iExpr : Expr) : MetaM (Nat × Expr × Expr) := do
      let k ← evalConcreteNat iExpr
      let vk := if hk : k < vars.size then vars[k] else mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let rflK ←
        if isMaskLetVar (← getLCtx) vk then
          pure (mkGetEnvProof tCur k vk)
        else
          mkEqRefl vk
      return (k, vk, rflK)
    let lookupTruePf? (v : Expr) : Option Expr :=
      if v.isFVar then trueProofs.get? v.fvarId! else none
    let pushPure1 (thmName : Name) (extraArgs : Array (Option Expr)) (rhs : Expr)
        (truePf? : Option Expr := none) : MetaM (Expr × MVarId × Array LocalDecl) := do
      withLetDecl (Name.mkSimple s!"v{nCur}") bv64 rhs fun vFVar => do
        let tNext := mkSetEnv tCur nCur vFVar
        let tfNext := match truePf? with
          | some pf => trueProofs.insert vFVar.fvarId! pf
          | none => trueProofs
        let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
          (idx + 1) tNext (nCur + 1) fuelCur (vars.push vFVar) tfNext
        let letPf := subPf
        let pendHere ← #[vFVar].mapM fun v => v.fvarId!.getDecl
        let pf ← mkAppSome thmName (#[some mem, some sponge, some callOk,
          some tCur, some (mkNatLit nCur), some fuelCur, some post] ++ extraArgs ++ #[some tailList, some letPf])
        return (pf, gid, pendHere ++ pend)

    if fn.isConstOf ``SOp.const && args.size == 1 then
      let c := args[0]!
      let bit0Expr ← mkAppM ``BitVec.getLsbD #[c, mkNatLit 0]
      let truePf? ← if (← whnf bit0Expr).isConstOf ``Bool.true then
        let eqTy ← mkEq bit0Expr (mkConst ``Bool.true)
        let pf ← mkDecideProof eqTy
        pure (some pf)
      else
        pure none
      pushPure1 ``opsBWP_const #[some c] c truePf?
    else if fn.isConstOf ``SOp.xor && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs ← mkAppM ``HXor.hXor #[va, vb]
      pushPure1 ``opsBWP_xor #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.not && args.size == 1 then
      let (_, va, ra) ← getVar args[0]!
      let rhs ← mkAppM ``Complement.complement #[va]
      pushPure1 ``opsBWP_not #[some args[0]!, some va, some ra] rhs
    else if fn.isConstOf ``SOp.and && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs ← mkAppM ``HAnd.hAnd #[va, vb]
      let truePf? := match lookupTruePf? va, lookupTruePf? vb with
        | some pa, some pb => some (mkApp4 (mkConst ``bit0_and_true) va vb pa pb)
        | _, _ => none
      pushPure1 ``opsBWP_and #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs truePf?
    else if fn.isConstOf ``SOp.or && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs ← mkAppM ``HOr.hOr #[va, vb]
      pushPure1 ``opsBWP_or #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.shift && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let sh := args[1]!
      let rhs := mkApp2 (mkConst ``ShiftOp.eval) sh va
      pushPure1 ``opsBWP_shift #[some args[0]!, some sh, some va, some ra] rhs
    else if fn.isConstOf ``SOp.add && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs ← mkAppM ``HAdd.hAdd #[va, vb]
      pushPure1 ``opsBWP_add #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.sub && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs ← mkAppM ``HSub.hSub #[va, vb]
      pushPure1 ``opsBWP_sub #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.ltu && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let rhs := mkApp2 (mkConst ``ltuMask64) va vb
      pushPure1 ``opsBWP_ltu #[some args[0]!, some args[1]!, some va, some vb, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.isZero && args.size == 1 then
      let (_, va, ra) ← getVar args[0]!
      let rhs := mkApp (mkConst ``isZeroMask64) va
      pushPure1 ``opsBWP_isZero #[some args[0]!, some va, some ra] rhs
    else if fn.isConstOf ``SOp.neZero && args.size == 1 then
      let (_, va, ra) ← getVar args[0]!
      let rhs := mkApp (mkConst ``neZeroMask64) va
      pushPure1 ``opsBWP_neZero #[some args[0]!, some va, some ra] rhs
    else if fn.isConstOf ``SOp.bit0 && args.size == 1 then
      let (_, va, ra) ← getVar args[0]!
      let bExpr ← mkAppM ``BitVec.getLsbD #[va, mkNatLit 0]
      let rhs := mkApp (mkConst ``maskOf) bExpr
      pushPure1 ``opsBWP_bit0 #[some args[0]!, some va, some ra] rhs
    else if fn.isConstOf ``SOp.mux && args.size == 3 then
      let (_, vm, rm) ← getVar args[0]!
      let (_, va, ra) ← getVar args[1]!
      let (_, vb, rb) ← getVar args[2]!
      let rhs := mkApp3 (mkConst ``muxVal64) vm va vb
      pushPure1 ``opsBWP_mux #[some args[0]!, some args[1]!, some args[2]!, some vm, some va, some vb, some rm, some ra, some rb] rhs
    else if fn.isConstOf ``SOp.mul && args.size == 2 then
      let (_, va, ra) ← getVar args[0]!
      let (_, vb, rb) ← getVar args[1]!
      let vaNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) va
      let vbNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) vb
      let prod ← mkAppM ``HMul.hMul #[vaNat, vbNat]
      let two64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
      let hiNat ← mkAppM ``HDiv.hDiv #[prod, two64]
      let loExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) prod
      let hiExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) hiNat
      withLetDecl (Name.mkSimple s!"v{nCur}") bv64 loExpr fun vLo => do
        withLetDecl (Name.mkSimple s!"v{nCur + 1}") bv64 hiExpr fun vHi => do
          let tNext := mkSetEnv (mkSetEnv tCur nCur vLo) (nCur + 1) vHi
          let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
            (idx + 1) tNext (nCur + 2) fuelCur ((vars.push vLo).push vHi) trueProofs
          let letPf := subPf
          let pendHere ← #[vLo, vHi].mapM fun v => v.fvarId!.getDecl
          let pf ← mkAppSome ``opsBWP_mul #[some mem, some sponge, some callOk,
            some tCur, some (mkNatLit nCur), some fuelCur, some post,
            some args[0]!, some args[1]!, some va, some vb, some ra, some rb, some tailList, some letPf]
          return (pf, gid, pendHere ++ pend)
    else if fn.isConstOf ``SOp.trap && args.size == 1 then
      let (_, vc, rc) ← getVar args[0]!
      let bExpr ← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]
      let hypTy ← mkEq bExpr (mkConst ``Bool.false)
      withLocalDeclD (Name.mkSimple s!"htrap{idx}") hypTy fun hFVar => do
        let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
          (idx + 1) tCur nCur fuelCur vars trueProofs
        let lamPf ← mkLambdaFVars #[hFVar] (wrapLets pend subPf)
        let pf ← mkAppOptM ``opsBWP_trap #[some mem, some sponge, some callOk,
          some tCur, some (mkNatLit nCur), some fuelCur, some post,
          some args[0]!, some vc, some rc, some tailList, some lamPf]
        return (pf, gid, #[])
    else if fn.isConstOf ``SOp.consRead && args.size == 2 then
      let (_, vc, rc) ← getVar args[0]!
      let (_, vp, rp) ← getVar args[1]!
      let cell := mkApp mem vp
      let fst := mkProj ``Prod 0 cell
      let snd := mkProj ``Prod 1 cell
      if let some rflOn := lookupTruePf? vc then
        withLetDecl (Name.mkSimple s!"v{nCur}") bv64 fst fun v0 => do
          withLetDecl (Name.mkSimple s!"v{nCur + 1}") bv64 snd fun v1 => do
            let tNext := mkSetEnv (mkSetEnv tCur nCur v0) (nCur + 1) v1
            let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
              (idx + 1) tNext (nCur + 2) fuelCur ((vars.push v0).push v1) trueProofs
            let letPf := subPf
            let pendHere ← #[v0, v1].mapM fun v => v.fvarId!.getDecl
            let pf ← mkAppSome ``opsBWP_consRead_on #[some mem, some sponge, some callOk,
              some tCur, some (mkNatLit nCur), some fuelCur, some post,
              some args[0]!, some args[1]!, some vc, some vp, some rc, some rp, some rflOn, some tailList, some letPf]
            return (pf, gid, pendHere ++ pend)
      else
        let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
        let condEq ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let r0 ← mkAppM ``ite #[condEq, fst, z]
        let r1 ← mkAppM ``ite #[condEq, snd, z]
        withLetDecl (Name.mkSimple s!"v{nCur}") bv64 r0 fun v0 => do
          withLetDecl (Name.mkSimple s!"v{nCur + 1}") bv64 r1 fun v1 => do
            let tNext := mkSetEnv (mkSetEnv tCur nCur v0) (nCur + 1) v1
            let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
              (idx + 1) tNext (nCur + 2) fuelCur ((vars.push v0).push v1) trueProofs
            let letPf := subPf
            let pendHere ← #[v0, v1].mapM fun v => v.fvarId!.getDecl
            let pf ← mkAppSome ``opsBWP_consRead #[some mem, some sponge, some callOk,
              some tCur, some (mkNatLit nCur), some fuelCur, some post,
              some args[0]!, some args[1]!, some vc, some vp, some rc, some rp, some tailList, some letPf]
            return (pf, gid, pendHere ++ pend)
    else if fn.isConstOf ``SOp.hashRead && args.size == 2 then
      let (_, vc, rc) ← getVar args[0]!
      let (_, vp, rp) ← getVar args[1]!
      let one64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
      let vp1 ← mkAppM ``HXor.hXor #[vp, one64]
      let c0 := mkApp mem vp
      let c1 := mkApp mem vp1
      let f0 := mkProj ``Prod 0 c0
      let f1 := mkProj ``Prod 1 c0
      let f2 := mkProj ``Prod 0 c1
      let f3 := mkProj ``Prod 1 c1
      if let some rflOn := lookupTruePf? vc then
        withLetDecl (Name.mkSimple s!"v{nCur}") bv64 f0 fun v0 => do
          withLetDecl (Name.mkSimple s!"v{nCur + 1}") bv64 f1 fun v1 => do
            withLetDecl (Name.mkSimple s!"v{nCur + 2}") bv64 f2 fun v2 => do
              withLetDecl (Name.mkSimple s!"v{nCur + 3}") bv64 f3 fun v3 => do
                let tNext := mkSetEnv (mkSetEnv (mkSetEnv (mkSetEnv tCur nCur v0) (nCur + 1) v1) (nCur + 2) v2) (nCur + 3) v3
                let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                  (idx + 1) tNext (nCur + 4) fuelCur ((((vars.push v0).push v1).push v2).push v3) trueProofs
                let letPf := subPf
                let pendHere ← #[v0, v1, v2, v3].mapM fun v => v.fvarId!.getDecl
                let pf ← mkAppSome ``opsBWP_hashRead_on #[some mem, some sponge, some callOk,
                  some tCur, some (mkNatLit nCur), some fuelCur, some post,
                  some args[0]!, some args[1]!, some vc, some vp, some rc, some rp, some rflOn, some tailList, some letPf]
                return (pf, gid, pendHere ++ pend)
      else
        let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
        let condEq ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let r0 ← mkAppM ``ite #[condEq, f0, z]
        let r1 ← mkAppM ``ite #[condEq, f1, z]
        let r2 ← mkAppM ``ite #[condEq, f2, z]
        let r3 ← mkAppM ``ite #[condEq, f3, z]
        withLetDecl (Name.mkSimple s!"v{nCur}") bv64 r0 fun v0 => do
          withLetDecl (Name.mkSimple s!"v{nCur + 1}") bv64 r1 fun v1 => do
            withLetDecl (Name.mkSimple s!"v{nCur + 2}") bv64 r2 fun v2 => do
              withLetDecl (Name.mkSimple s!"v{nCur + 3}") bv64 r3 fun v3 => do
                let tNext := mkSetEnv (mkSetEnv (mkSetEnv (mkSetEnv tCur nCur v0) (nCur + 1) v1) (nCur + 2) v2) (nCur + 3) v3
                let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                  (idx + 1) tNext (nCur + 4) fuelCur ((((vars.push v0).push v1).push v2).push v3) trueProofs
                let letPf := subPf
                let pendHere ← #[v0, v1, v2, v3].mapM fun v => v.fvarId!.getDecl
                let pf ← mkAppSome ``opsBWP_hashRead #[some mem, some sponge, some callOk,
                  some tCur, some (mkNatLit nCur), some fuelCur, some post,
                  some args[0]!, some args[1]!, some vc, some vp, some rc, some rp, some tailList, some letPf]
                return (pf, gid, pendHere ++ pend)
    else if fn.isConstOf ``SOp.consAlloc && args.size == 3 then
      let (_, vc, rc) ← getVar args[0]!
      let (_, vf, rf) ← getVar args[1]!
      let (_, vs, rs) ← getVar args[2]!
      let pair ← mkAppM ``Prod.mk #[vf, vs]
      if let some rflOn := lookupTruePf? vc then
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ptr => do
          let hTy ← mkEq (mkApp mem ptr) pair
          withLocalDeclD (Name.mkSimple s!"halloc{idx}") hTy fun hAlloc => do
            let tNext := mkSetEnv tCur nCur ptr
            let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
              (idx + 1) tNext (nCur + 1) fuelCur (vars.push ptr) trueProofs
            let lamPf ← mkLambdaFVars #[ptr, hAlloc] (wrapLets pend subPf)
            let pf ← mkAppOptM ``opsBWP_consAlloc_on #[some mem, some sponge, some callOk,
              some tCur, some (mkNatLit nCur), some fuelCur, some post,
              some args[0]!, some args[1]!, some args[2]!, some vc, some vf, some vs,
              some rc, some rf, some rs, some rflOn, some tailList, some lamPf]
            return (pf, gid, #[])
      else
        let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
        let condT ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let condF ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.false)
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ptr => do
          let hTTy ← mkArrow condT (← mkEq (mkApp mem ptr) pair)
          let hFTy ← mkArrow condF (← mkEq ptr z)
          withLocalDeclD (Name.mkSimple s!"hallocT{idx}") hTTy fun hT => do
            withLocalDeclD (Name.mkSimple s!"hallocF{idx}") hFTy fun hF => do
              let tNext := mkSetEnv tCur nCur ptr
              let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                (idx + 1) tNext (nCur + 1) fuelCur (vars.push ptr) trueProofs
              let lamPf ← mkLambdaFVars #[ptr, hT, hF] (wrapLets pend subPf)
              let pf ← mkAppOptM ``opsBWP_consAlloc #[some mem, some sponge, some callOk,
                some tCur, some (mkNatLit nCur), some fuelCur, some post,
                some args[0]!, some args[1]!, some args[2]!, some vc, some vf, some vs,
                some rc, some rf, some rs, some tailList, some lamPf]
              return (pf, gid, #[])
    else if fn.isConstOf ``SOp.hashAlloc && args.size == 5 then
      let (_, vc, rc) ← getVar args[0]!
      let (_, vv0, r0) ← getVar args[1]!
      let (_, vv1, r1) ← getVar args[2]!
      let (_, vv2, r2) ← getVar args[3]!
      let (_, vv3, r3) ← getVar args[4]!
      let p01 ← mkAppM ``Prod.mk #[vv0, vv1]
      let p23 ← mkAppM ``Prod.mk #[vv2, vv3]
      let one64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
      if let some rflOn := lookupTruePf? vc then
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ptr => do
          let ptr1 ← mkAppM ``HXor.hXor #[ptr, one64]
          let eq0 ← mkEq (mkApp mem ptr) p01
          let eq1 ← mkEq (mkApp mem ptr1) p23
          let hTy := mkApp2 (mkConst ``And) eq0 eq1
          withLocalDeclD (Name.mkSimple s!"halloc{idx}") hTy fun hAlloc => do
            let tNext := mkSetEnv tCur nCur ptr
            let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
              (idx + 1) tNext (nCur + 1) fuelCur (vars.push ptr) trueProofs
            let lamPf ← mkLambdaFVars #[ptr, hAlloc] (wrapLets pend subPf)
            let pf ← mkAppOptM ``opsBWP_hashAlloc_on #[some mem, some sponge, some callOk,
              some tCur, some (mkNatLit nCur), some fuelCur, some post,
              some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
              some vc, some vv0, some vv1, some vv2, some vv3,
              some rc, some r0, some r1, some r2, some r3, some rflOn, some tailList, some lamPf]
            return (pf, gid, #[])
      else
        let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
        let condT ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let condF ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.false)
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ptr => do
          let ptr1 ← mkAppM ``HXor.hXor #[ptr, one64]
          let eq0 ← mkEq (mkApp mem ptr) p01
          let eq1 ← mkEq (mkApp mem ptr1) p23
          let hTTy ← mkArrow condT (mkApp2 (mkConst ``And) eq0 eq1)
          let hFTy ← mkArrow condF (← mkEq ptr z)
          withLocalDeclD (Name.mkSimple s!"hallocT{idx}") hTTy fun hT => do
            withLocalDeclD (Name.mkSimple s!"hallocF{idx}") hFTy fun hF => do
              let tNext := mkSetEnv tCur nCur ptr
              let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                (idx + 1) tNext (nCur + 1) fuelCur (vars.push ptr) trueProofs
              let lamPf ← mkLambdaFVars #[ptr, hT, hF] (wrapLets pend subPf)
              let pf ← mkAppOptM ``opsBWP_hashAlloc #[some mem, some sponge, some callOk,
                some tCur, some (mkNatLit nCur), some fuelCur, some post,
                some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
                some vc, some vv0, some vv1, some vv2, some vv3,
                some rc, some r0, some r1, some r2, some r3, some tailList, some lamPf]
              return (pf, gid, #[])
    else if fn.isConstOf ``SOp.hash && args.size == 2 then
      let (_, vc, rc) ← getVar args[0]!
      let insIdxs ← evalConcreteNatList args[1]!
      let vinsArr := insIdxs.map fun k => vars[k]!
      let vinsExpr := mkListExpr bv64 vinsArr
      let lctx ← getLCtx
      let rflIns ←
        if vinsArr.any (isMaskLetVar lctx) then pure (mkMapGetEnvProof tCur insIdxs vars)
        else mkEqRefl vinsExpr
      let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let mkSpongeBody (o0 o1 o2 o3 : Expr) : MetaM Expr := do
        let sp ← mkAppM ``HAppend.hAppend #[vinsExpr, mkListExpr bv64 #[o0, o1, o2, o3]]
        return mkApp sponge sp
      if let some rflOn := lookupTruePf? vc then
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun o0 => do
          withLocalDeclD (Name.mkSimple s!"v{nCur + 1}") bv64 fun o1 => do
            withLocalDeclD (Name.mkSimple s!"v{nCur + 2}") bv64 fun o2 => do
              withLocalDeclD (Name.mkSimple s!"v{nCur + 3}") bv64 fun o3 => do
                let hTy ← mkSpongeBody o0 o1 o2 o3
                withLocalDeclD (Name.mkSimple s!"hhash{idx}") hTy fun hH => do
                  let tNext := mkSetEnv (mkSetEnv (mkSetEnv (mkSetEnv tCur nCur o0) (nCur + 1) o1) (nCur + 2) o2) (nCur + 3) o3
                  let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                    (idx + 1) tNext (nCur + 4) fuelCur ((((vars.push o0).push o1).push o2).push o3) trueProofs
                  let lamPf ← mkLambdaFVars #[o0, o1, o2, o3, hH] (wrapLets pend subPf)
                  let pf ← mkAppOptM ``opsBWP_hash_on #[some mem, some sponge, some callOk,
                    some tCur, some (mkNatLit nCur), some fuelCur, some post,
                    some args[0]!, some args[1]!, some vc, some vinsExpr, some rc, some rflIns, some rflOn,
                    some tailList, some lamPf]
                  return (pf, gid, #[])
      else
        let condT ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let condF ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.false)
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun o0 => do
          withLocalDeclD (Name.mkSimple s!"v{nCur + 1}") bv64 fun o1 => do
            withLocalDeclD (Name.mkSimple s!"v{nCur + 2}") bv64 fun o2 => do
              withLocalDeclD (Name.mkSimple s!"v{nCur + 3}") bv64 fun o3 => do
                let hTTy ← mkArrow condT (← mkSpongeBody o0 o1 o2 o3)
                let fBody := mkApp2 (mkConst ``And) (← mkEq o0 z)
                  (mkApp2 (mkConst ``And) (← mkEq o1 z) (mkApp2 (mkConst ``And) (← mkEq o2 z) (← mkEq o3 z)))
                let hFTy ← mkArrow condF fBody
                withLocalDeclD (Name.mkSimple s!"hhashT{idx}") hTTy fun hT => do
                  withLocalDeclD (Name.mkSimple s!"hhashF{idx}") hFTy fun hF => do
                    let tNext := mkSetEnv (mkSetEnv (mkSetEnv (mkSetEnv tCur nCur o0) (nCur + 1) o1) (nCur + 2) o2) (nCur + 3) o3
                    let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                      (idx + 1) tNext (nCur + 4) fuelCur ((((vars.push o0).push o1).push o2).push o3) trueProofs
                    let lamPf ← mkLambdaFVars #[o0, o1, o2, o3, hT, hF] (wrapLets pend subPf)
                    let pf ← mkAppOptM ``opsBWP_hash #[some mem, some sponge, some callOk,
                      some tCur, some (mkNatLit nCur), some fuelCur, some post,
                      some args[0]!, some args[1]!, some vc, some vinsExpr, some rc, some rflIns,
                      some tailList, some lamPf]
                    return (pf, gid, #[])
    else if fn.isConstOf ``SOp.call && args.size == 6 then
      let (_, vc, rc) ← getVar args[0]!
      let (_, vk, rk) ← getVar args[1]!
      let (_, va0, r0) ← getVar args[2]!
      let (_, va1, r1) ← getVar args[3]!
      let csIdxs ← evalConcreteNatList args[4]!
      let vcsArr := csIdxs.map fun k => vars[k]!
      let vcsExpr := mkListExpr bv64 vcsArr
      let lctx ← getLCtx
      let rflCs ←
        if vcsArr.any (isMaskLetVar lctx) then pure (mkMapGetEnvProof tCur csIdxs vars)
        else mkEqRefl vcsExpr
      let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      if let some rflOn := lookupTruePf? vc then
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ret => do
          withLocalDeclD (Name.mkSimple s!"fuel{idx}") bv64 fun fuel' => do
            let srec ← mkAppM ``SRec.mk #[vk, va0, va1, fuelCur, ret, fuel', z, vcsExpr]
            let hTy := mkApp callOk srec
            withLocalDeclD (Name.mkSimple s!"hcall{idx}") hTy fun hC => do
              let tNext := mkSetEnv tCur nCur ret
              let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                (idx + 1) tNext (nCur + 1) fuel' (vars.push ret) trueProofs
              let lamPf ← mkLambdaFVars #[ret, fuel', hC] (wrapLets pend subPf)
              let pf ← mkAppOptM ``opsBWP_call_on #[some mem, some sponge, some callOk,
                some tCur, some (mkNatLit nCur), some fuelCur, some post,
                some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!,
                some vc, some vk, some va0, some va1, some vcsExpr,
                some rc, some rk, some r0, some r1, some rflCs, some rflOn, some tailList, some lamPf]
              return (pf, gid, #[])
      else
        let condT ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let condF ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.false)
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ret => do
          withLocalDeclD (Name.mkSimple s!"fuel{idx}") bv64 fun fuel' => do
            let srec ← mkAppM ``SRec.mk #[vk, va0, va1, fuelCur, ret, fuel', z, vcsExpr]
            let hTTy ← mkArrow condT (mkApp callOk srec)
            let hFTy ← mkArrow condF (mkApp2 (mkConst ``And) (← mkEq ret z) (← mkEq fuel' fuelCur))
            withLocalDeclD (Name.mkSimple s!"hcallT{idx}") hTTy fun hT => do
              withLocalDeclD (Name.mkSimple s!"hcallF{idx}") hFTy fun hF => do
                let tNext := mkSetEnv tCur nCur ret
                let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                  (idx + 1) tNext (nCur + 1) fuel' (vars.push ret) trueProofs
                let lamPf ← mkLambdaFVars #[ret, fuel', hT, hF] (wrapLets pend subPf)
                let pf ← mkAppOptM ``opsBWP_call #[some mem, some sponge, some callOk,
                  some tCur, some (mkNatLit nCur), some fuelCur, some post,
                  some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!,
                  some vc, some vk, some va0, some va1, some vcsExpr,
                  some rc, some rk, some r0, some r1, some rflCs, some tailList, some lamPf]
                return (pf, gid, #[])
    else if fn.isConstOf ``SOp.callRow0 && args.size == 5 then
      let (_, vc, rc) ← getVar args[0]!
      let srcExpr := args[1]!
      let (_, va0, r0) ← getVar args[2]!
      let (_, va1, r1) ← getVar args[3]!
      let csIdxs ← evalConcreteNatList args[4]!
      let vcsArr := csIdxs.map fun k => vars[k]!
      let vcsExpr := mkListExpr bv64 vcsArr
      let lctx ← getLCtx
      let rflCs ←
        if vcsArr.any (isMaskLetVar lctx) then pure (mkMapGetEnvProof tCur csIdxs vars)
        else mkEqRefl vcsExpr
      let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let srcBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) srcExpr
      if let some rflOn := lookupTruePf? vc then
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ret => do
          withLocalDeclD (Name.mkSimple s!"fuel{idx}") bv64 fun fuel' => do
            let srec ← mkAppM ``SRec.mk #[srcBv, va0, va1, fuelCur, ret, fuel', z, vcsExpr]
            let hTy := mkApp callOk srec
            withLocalDeclD (Name.mkSimple s!"hcall{idx}") hTy fun hC => do
              let tNext := mkSetEnv tCur nCur ret
              let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                (idx + 1) tNext (nCur + 1) fuel' (vars.push ret) trueProofs
              let lamPf ← mkLambdaFVars #[ret, fuel', hC] (wrapLets pend subPf)
              let pf ← mkAppOptM ``opsBWP_callRow0_on #[some mem, some sponge, some callOk,
                some tCur, some (mkNatLit nCur), some fuelCur, some post,
                some args[0]!, some srcExpr, some args[2]!, some args[3]!, some args[4]!,
                some vc, some va0, some va1, some vcsExpr,
                some rc, some r0, some r1, some rflCs, some rflOn, some tailList, some lamPf]
              return (pf, gid, #[])
      else
        let condT ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.true)
        let condF ← mkEq (← mkAppM ``BitVec.getLsbD #[vc, mkNatLit 0]) (mkConst ``Bool.false)
        withLocalDeclD (Name.mkSimple s!"v{nCur}") bv64 fun ret => do
          withLocalDeclD (Name.mkSimple s!"fuel{idx}") bv64 fun fuel' => do
            let srec ← mkAppM ``SRec.mk #[srcBv, va0, va1, fuelCur, ret, fuel', z, vcsExpr]
            let hTTy ← mkArrow condT (mkApp callOk srec)
            let hFTy ← mkArrow condF (mkApp2 (mkConst ``And) (← mkEq ret z) (← mkEq fuel' fuelCur))
            withLocalDeclD (Name.mkSimple s!"hcallT{idx}") hTTy fun hT => do
              withLocalDeclD (Name.mkSimple s!"hcallF{idx}") hFTy fun hF => do
                let tNext := mkSetEnv tCur nCur ret
                let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                  (idx + 1) tNext (nCur + 1) fuel' (vars.push ret) trueProofs
                let lamPf ← mkLambdaFVars #[ret, fuel', hT, hF] (wrapLets pend subPf)
                let pf ← mkAppOptM ``opsBWP_callRow0 #[some mem, some sponge, some callOk,
                  some tCur, some (mkNatLit nCur), some fuelCur, some post,
                  some args[0]!, some srcExpr, some args[2]!, some args[3]!, some args[4]!,
                  some vc, some va0, some va1, some vcsExpr,
                  some rc, some r0, some r1, some rflCs, some tailList, some lamPf]
                return (pf, gid, #[])
    else if fn.isConstOf ``SOp.block && args.size == 2 then
      -- the circuit's assignment `w{idx}`, `hsat{idx} : c.val.Sat w{idx}`,
      -- `hin{idx} : ∀ i < inputWords, w{idx} i = [ins].getD i 0#64`, and the output words as
      -- `let v{n+j} := w{idx} (outputOffset + j)`
      let c := args[0]!
      let insIdxs ← evalConcreteNatList args[1]!
      let vinsArr := insIdxs.map fun k => vars[k]!
      let vinsExpr := mkListExpr bv64 vinsArr
      let lctx ← getLCtx
      let rflIns ←
        if vinsArr.any (isMaskLetVar lctx) then pure (mkMapGetEnvProof tCur insIdxs vars)
        else mkEqRefl vinsExpr
      let cVal ← mkAppM ``Subtype.val #[c]
      let kIn ← evalConcreteNat (← mkAppM ``WordCircuit.inputWords #[cVal])
      let kOut ← evalConcreteNat (← mkAppM ``WordCircuit.outputWords #[cVal])
      let off ← evalConcreteNat (← mkAppM ``WordCircuit.outputOffset #[cVal])
      let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
      let wTy ← mkArrow (mkConst ``Nat) bv64
      -- the rule applied to everything but its continuation; the continuation's goal is the
      -- rule's own `t.setList n ..` form, stated over the concrete trie through a type hint (the
      -- kernel checks the two agree)
      let rulePart := mkAppN (mkConst ``opsBWP_block_sat) #[mem, sponge, callOk, tCur, mkNatLit nCur,
        fuelCur, post, c, args[1]!, vinsExpr, rflIns, tailList]
      let hkTy := (← whnf (← inferType rulePart)).bindingDomain!
      withLocalDeclD (Name.mkSimple s!"w{idx}") wTy fun w => do
        let satTy ← mkAppM ``WordCircuit.Sat #[cVal, w]
        let inTy ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          let lt ← mkAppM ``LT.lt #[i, mkNatLit kIn]
          let eq ← mkEq (mkApp w i) (← mkAppM ``List.getD #[vinsExpr, i, z])
          mkForallFVars #[i] (← mkArrow lt eq)
        withLocalDeclD (Name.mkSimple s!"hsat{idx}") satTy fun hS => do
          withLocalDeclD (Name.mkSimple s!"hin{idx}") inTy fun hI => do
            let goalTy := hkTy.bindingBody!.bindingBody!.bindingBody!.instantiateRev #[w, hS, hI]
            let body (outs : Array Expr) : MetaM (Expr × MVarId × Array LocalDecl) := do
              let mut tNext := tCur
              for j in [:outs.size] do
                tNext := mkSetEnv tNext (nCur + j) outs[j]!
              let (subPf, gid, pend) ← buildOpsBWPProof topIdx mem sponge callOk post opsArr tailsArr
                (idx + 1) tNext (nCur + kOut) fuelCur (vars ++ outs) trueProofs
              let outDecls ← outs.mapM fun o => o.fvarId!.getDecl
              let letPf := wrapLets (outDecls ++ pend) subPf
              let lamPf ← mkLambdaFVars #[w, hS, hI] (← mkExpectedTypeHint letPf goalTy)
              return (mkApp rulePart lamPf, gid, #[])
            let run := (List.range kOut).foldr
              (fun j (cont : Array Expr → MetaM (Expr × MVarId × Array LocalDecl)) (acc : Array Expr) =>
                withLetDecl (Name.mkSimple s!"v{nCur + j}") bv64 (mkApp w (mkNatLit (off + j)))
                  fun o => cont (acc.push o))
              body
            run #[]
    else
      throwError s!"sop_bvcgen: unhandled SOp '{op}'"

/-- `e` in weak head normal form by the kernel's reducer, which shares the work of a region's
`SP` program run where `Meta.whnf` repeats it. -/
private def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => pure r
  | .error ex => throwError m!"sop_bvcgen (kernel): kernel whnf failed: {ex.toMessageData (← getOptions)}"

private def kernelNat (e : Expr) : MetaM Nat := do
  let r ← kernelWhnf e
  if let some k := r.rawNatLit? then return k
  else if r.isConstOf ``Nat.zero then return 0
  else throwError s!"sop_bvcgen (kernel): expected a closed Nat, got {r}"

/-- The numbers `packLitCode` packed, in order. -/
private def unpackLitCode (n : Nat) : Array Nat := Id.run do
  let mut n := n
  let mut out : Array Nat := #[]
  while n > 1 do
    out := out.push (n % 2 ^ 64)
    n := n / 2 ^ 64
  return out

/-- A reader of the numbers of `SOp.litCode`, in order. -/
private abbrev CodeM := StateT (Array Nat × Nat) MetaM

private def codeNext : CodeM Nat := do
  let (a, i) ← get
  let some v := a[i]? | throwError "sop_bvcgen (kernel): the operations' code ended early"
  set (a, i + 1)
  return v

private def codeBool : CodeM Expr := do
  return if (← codeNext) == 0 then mkConst ``Bool.false else mkConst ``Bool.true

private def codeU8 : CodeM Expr := do
  let k ← codeNext
  liftM (mkNumeral (mkConst ``UInt8) k : MetaM Expr)

private def codeNats : CodeM Expr := do
  let len ← codeNext
  let mut xs : Array Expr := #[]
  for _ in [:len] do
    xs := xs.push (mkNatLit (← codeNext))
  return mkListExpr (mkConst ``Nat) xs

private def codeShift : CodeM Expr := do
  let tag ← codeNext
  let ctors := #[``ShiftOp.id, ``ShiftOp.sll, ``ShiftOp.srl, ``ShiftOp.sar, ``ShiftOp.rotr32,
    ``ShiftOp.rotr64, ``ShiftOp.sll32, ``ShiftOp.srl32]
  if tag == 0 then return mkConst ``ShiftOp.id
  else if tag < 8 then return mkApp (mkConst ctors[tag]!) (← codeU8)
  else if tag == 8 then
    let a ← codeBool
    let b ← codeBool
    let r ← codeU8
    let c ← codeBool
    return mkApp4 (mkConst ``ShiftOp.laneRot32) a b r c
  else if tag == 9 then
    let fin (n v : Nat) : Expr :=
      mkApp3 (mkConst ``Fin.ofNat) (mkNatLit n) (mkApp (mkConst ``Nat.instNeZeroSucc) (mkNatLit (n - 1))) (mkNatLit v)
    let r ← codeNext
    let a ← codeNext
    let k ← codeNext
    let st ← codeNext
    let l ← codeNext
    return mkApp3 (mkConst ``ShiftOp.rsm) (fin 64 r) (fin 64 a)
      (mkApp3 (mkConst ``Dsig.Compiler.SlabCircuit.MaskCode.mk) (fin 7 k) (fin 64 st) (fin 64 l))
  else throwError s!"sop_bvcgen (kernel): shift code {tag}"

private def codeStaticAt : CodeM Expr := do
  let tag ← codeNext
  let v ← codeNext
  return mkApp (mkConst (if tag == 0 then ``StaticAt.shift else ``StaticAt.row)) (mkNatLit v)

/-- An argument of type `ty` from the code: numbers, lists of numbers, booleans, words, shift
operations and static positions are literals; any other argument is the operation's own. -/
private def codeArg (ty : Expr) (own : Unit → MetaM Expr) : CodeM Expr := do
  if ty.isConstOf ``Nat then return mkNatLit (← codeNext)
  else if ty.isAppOfArity ``List 1 && ty.appArg!.isConstOf ``Nat then codeNats
  else if ty.isConstOf ``Bool then codeBool
  else if ty.isAppOfArity ``BitVec 1 then
    return mkApp2 (mkConst ``BitVec.ofNat) ty.appArg! (mkNatLit (← codeNext))
  else if ty.isConstOf ``ShiftOp then codeShift
  else if ty.isConstOf ``StaticAt then codeStaticAt
  else liftM (own ())

/-- The operation list of `e` with every operation's arguments as literals: one kernel evaluation
of `opsLitCode e` reads every number, and only an operation with an argument
outside the code (a hosted circuit, field data, a public table) is read from the list itself. -/
private partial def kernelOpList (e : Expr) : MetaM (Array Expr) := do
  let packed ← kernelNat (mkApp (mkConst ``opsLitCode) e)
  if packed == 0 then throwError "sop_bvcgen (kernel): an operation's number does not fit 64 bits"
  let code := unpackLitCode packed
  let ctors := (← getConstInfoInduct ``SOp).ctors.toArray
  let mut out : Array Expr := #[]
  let mut st : Array Nat × Nat := (code, 0)
  let mut cur := e
  while st.2 < code.size do
    let tag := code[st.2]!
    st := (st.1, st.2 + 1)
    let some ctor := ctors[tag]? | throwError s!"sop_bvcgen (kernel): operation code {tag}"
    -- The list cell of this operation, for arguments outside the code.
    cur ← kernelWhnf cur
    unless cur.isAppOfArity ``List.cons 3 do
      throwError s!"sop_bvcgen (kernel): non-concrete SOp list {cur}"
    let cell := cur.getAppArgs[1]!
    cur := cur.getAppArgs[2]!
    -- `tread`, `extLin` and `block` carry arguments outside the code.
    let hd ← if tag == 25 || tag == 26 || tag == 30 then kernelWhnf cell else pure cell
    let mut ty ← inferType (mkConst ctor)
    let mut args : Array Expr := #[]
    for i in [:(← getConstInfoCtor ctor).numFields] do
      let ty' ← whnf ty
      let .forallE _ dom body _ := ty' | throwError s!"sop_bvcgen (kernel): constructor type {ty'}"
      let (a, st') ← (codeArg dom fun _ => do
          unless hd.isAppOf ctor do
            throwError s!"sop_bvcgen (kernel): operation {hd} is not {ctor}"
          pure hd.getAppArgs[i]!).run st
      st := st'
      args := args.push a
      ty := body.instantiate1 a
    out := out.push (mkAppN (mkConst ctor) args)
  if !(← kernelWhnf cur).isAppOfArity ``List.nil 1 then
    throwError "sop_bvcgen (kernel): the operations' code ended before the list"
  return out

/-- `Post` with each closed index `k` of a `ValEnv.get _ k` as a literal, read by the kernel. -/
private def kernelPostIdx (post : Expr) : MetaM Expr :=
  Core.transform post (pre := fun sub => do
    if sub.isAppOfArity ``ValEnv.get 2 then
      let k := sub.appArg!
      if !k.hasLooseBVars && !k.hasFVar && !k.hasMVar && k.rawNatLit?.isNone then
        return .done (mkApp2 (mkConst ``ValEnv.get) sub.appFn!.appArg! (mkNatLit (← kernelNat k)))
    return .continue)

/-- The elements of a list whose spine `whnf` reaches (at most `2 ^ 20` of them). -/
private partial def listElems (e : Expr) : MetaM (Option (Array Expr)) := do
  let mut cur := e
  let mut out : Array Expr := #[]
  for _ in [:2 ^ 20] do
    cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then return some out
    else if cur.isAppOfArity ``List.cons 3 then
      out := out.push cur.appFn!.appArg!
      cur := cur.appArg!
    else return none
  return none

private def sopBvcgenCore (useKernel : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let tgt := (← instantiateMVars (← goal.getType)).consumeMData
  unless tgt.isAppOfArity ``OpsBWP 8 do
    throwError "sop_bvcgen: goal must be `OpsBWP mem sponge CallOk ops t n fuel Post`"
  let gArgs := tgt.getAppArgs
  let mem := gArgs[0]!
  let sponge := gArgs[1]!
  let callOk := gArgs[2]!
  let opsExpr := gArgs[3]!
  let tInit := gArgs[4]!
  let nInit ← evalConcreteNat gArgs[5]!
  let fuelInit := gArgs[6]!
  let postInit ← if useKernel then kernelPostIdx gArgs[7]! else pure gArgs[7]!

  -- 1. Extract concrete `[op_0, ..., op_{m-1}]` once and prebuild suffix lists `tailsArr[i] = ops[i+1..]`.
  let opsArr ← if useKernel then kernelOpList opsExpr else evalConcreteOpList opsExpr
  let sopTy := mkConst ``SOp
  let nilOps := mkApp (mkConst ``List.nil [Level.zero]) sopTy
  let mut tailsRev : Array Expr := #[]
  let mut curList := nilOps
  for i in [:opsArr.size] do
    let opIdx := opsArr.size - 1 - i
    tailsRev := tailsRev.push curList
    curList := mkApp3 (mkConst ``List.cons [Level.zero]) sopTy opsArr[opIdx]! curList
  let tailsArr := tailsRev.reverse

  -- 2. Extract initial `vars[0..nInit-1]` and normalize `tInit` to `((empty.set 0 v0).set 1 v1)...`
  -- An environment `ValEnv.ofList l` (the inputs and carried values) is read off the list `l`;
  -- `whnf` of each `ValEnv.get (ValEnv.ofList l) i` replays the whole fold of `set`s instead.
  let listed? ← do
    let t ← whnfR tInit
    if t.isAppOfArity ``ValEnv.ofList 1 then listElems t.appArg! else pure none
  let mut initVars : Array Expr := #[]
  let mut normT := mkConst ``ValEnv.empty
  for i in [:nInit] do
    let vi ← match listed? with
      | some xs => whnf (xs[i]?.getD (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)))
      | none => whnf (mkApp2 (mkConst ``ValEnv.get) tInit (mkNatLit i))
    initVars := initVars.push vi
    normT := mkSetEnv normT i vi

  let normTgt := mkAppN (mkConst ``OpsBWP) #[mem, sponge, callOk, curList, normT, mkNatLit nInit, fuelInit, postInit]
  let goal' ← goal.replaceTargetDefEq normTgt
  goal'.withContext do
    let (pf, finalGoal, pend) ← buildOpsBWPProof (← getLCtx).numIndices mem sponge callOk postInit opsArr tailsArr
      0 normT nInit fuelInit initVars {}
    goal'.assign (wrapLets pend pf)
    replaceMainGoal [finalGoal]

/-- **`sop_bvcgen` — $O(N \log N)$ Single-Pass `MetaM` Symbolic Execution Tactic Over `OpsBWP`!**
Steps through an arbitrary 250+ instruction `SP.region` / `SemSrc` in one `MetaM` pass with zero
`omega` calls, zero intermediate `MVarId` goals, and zero expression blowup (`let`-shared SSA wires). -/
elab "sop_bvcgen" : tactic => sopBvcgenCore false

/-- `sop_bvcgen` reading the operation list (and the closed indices the postcondition reads, such as
`src.ret`) with the kernel's reducer, each operation's arguments as literals. For regions whose
`SP` program `Meta.whnf` cannot run within memory (hundreds of operations built through loops and
hosted circuits, e.g. `RecordBook.kdfSrc`); the kernel checks that the literal list is the
region's. -/
elab "sop_bvcgen" "(" &"kernel" ")" : tactic => sopBvcgenCore true

end SopBvcgenElab

/-! ## 6. Modular `RegionSatisfiesContract` & Master `SemBook` Soundness Theorems -/

/-- **Modular Per-Region Verification Obligation (`RegionSatisfiesContract`).**
Asserts that whenever `src` runs to completion with `status = 0#64`, valid `mem`/`sponge` replies,
and valid subcalls (`ContractCallOk Contracts mem`), `src` establishes `Contracts src.regionId`. -/
def RegionSatisfiesContract (book : SemBook) (sponge : SpongeRel)
    (Contracts : BookContracts book) (src : SemSrc) : Prop :=
  ∀ (mem : Heap) (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply),
    cs.length = src.ncarry →
    (evalSrc src a0 a1 fuelIn cs rs).status = 0#64 →
    (∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk Contracts mem) qr) →
    Contracts src.regionId mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret

/-- Discharge `RegionSatisfiesContract` for a `SemDsl` (`SemM.regionC`) region via `SemBWP` + `sem_bvcgen`! -/
theorem regionSatisfiesContract_of_bwp {α : SemTy}
    (book : SemBook) (sponge : SpongeRel) (Contracts : BookContracts book)
    (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (hbwp : ∀ (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)),
      cs.length = ncarry →
      ∀ (V : Nat → BitVec 64) (es₁ : ESt),
        V 0 = a0 →
        V 1 = a1 →
        (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
        SemBWP mem sponge (ContractCallOk Contracts mem) V ⟨2 + ncarry⟩ true (3 + ncarry) es₁
          prog (fun retW _ _ => Contracts regionId mem a0 a1 cs (V retW.id))) :
    RegionSatisfiesContract book sponge Contracts (SemM.regionC regionId name cost ncarry prog) := by
  intro mem a0 a1 fuelIn cs rs hcs hstatus hlog
  obtain ⟨hsrc, hnof, _, _⟩ := semRegionC_no_slots regionId name cost ncarry prog
  let src := SemM.regionC regionId name cost ncarry prog
  have hrid : src.regionId = regionId := by show (SemM.regionC ..).regionId = regionId; rw [hsrc]
  have hnc : src.ncarry = ncarry := by show (SemM.regionC ..).ncarry = ncarry; rw [hsrc]
  rw [hnc] at hcs
  rw [hrid]
  refine (SemM.evalSrcC_wp regionId name cost ncarry prog a0 a1 fuelIn cs hcs rs
    (fun ret log =>
      (∀ qr ∈ log, EnvLogOk mem sponge (ContractCallOk Contracts mem) qr) →
      Contracts regionId mem a0 a1 cs ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF =>
      (hbwp mem a0 a1 cs hcs V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
    hstatus).2 hlog

/-- Specialized 0-carry `SemM.region` bridge to `RegionSatisfiesContract`. -/
theorem regionSatisfiesContract_of_bwp0 {α : SemTy}
    (book : SemBook) (sponge : SpongeRel) (Contracts : BookContracts book)
    (regionId : Nat) (name : String) (cost : Nat) (prog : SemM (W α))
    (hbwp : ∀ (mem : Heap) (a0 a1 : BitVec 64) (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = a0 →
      V 1 = a1 →
      SemBWP mem sponge (ContractCallOk Contracts mem) V ⟨2⟩ true 3 es₁
        prog (fun retW _ _ => Contracts regionId mem a0 a1 [] (V retW.id))) :
    RegionSatisfiesContract book sponge Contracts (SemM.region regionId name cost prog) :=
  regionSatisfiesContract_of_bwp book sponge Contracts regionId name cost 0 prog
    (fun mem a0 a1 cs hcs V es₁ h0 h1 _ => by
      have hnil : cs = [] := List.eq_nil_of_length_eq_zero hcs
      subst hnil
      exact hbwp mem a0 a1 V es₁ h0 h1)

/-- Discharge `RegionSatisfiesContract` for an arbitrary word-only `SemSrc` via `OpsBWPEnv`! -/
theorem regionSatisfiesContract_of_opsBWP
    (book : SemBook) (sponge : SpongeRel) (Contracts : BookContracts book)
    (src : SemSrc) (hNoF : ∀ op ∈ src.ops, op.noField = true)
    (hwp : ∀ (mem : Heap) (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)),
      cs.length = src.ncarry →
      OpsBWPEnv mem sponge (ContractCallOk Contracts mem) src.ops
        (ValEnv.ofList ([a0, a1] ++ cs)) (2 + cs.length) (fuelIn - BitVec.ofNat 64 src.cost)
        (fun tF _ => Contracts src.regionId mem a0 a1 cs (tF.get src.ret))) :
    RegionSatisfiesContract book sponge Contracts src :=
  fun mem a0 a1 fuelIn cs rs hcs hok hlog =>
    evalSrc_of_opsBWPEnv src hNoF mem sponge (ContractCallOk Contracts mem) a0 a1 fuelIn cs rs
      (Contracts src.regionId mem a0 a1 cs) (hwp mem a0 a1 fuelIn cs hcs) hok hlog

/-- Discharge `RegionSatisfiesContract` for any 0-carry word-only `SP.region` / `SemSrc` via `OpsBWP` + `sop_bvcgen`! -/
theorem regionSatisfiesContract_of_opsBWP0
    (book : SemBook) (sponge : SpongeRel) (Contracts : BookContracts book)
    (src : SemSrc) (hnc : src.ncarry = 0) (hAll : src.ops.all SOp.noField = true)
    (hwp : ∀ (mem : Heap) (a0 a1 fuelIn : BitVec 64),
      OpsBWP mem sponge (ContractCallOk Contracts mem) src.ops
        ((ValEnv.empty.set 0 a0).set 1 a1) 2 (fuelIn - BitVec.ofNat 64 src.cost)
        (fun tF _ => Contracts src.regionId mem a0 a1 [] (tF.get src.ret))) :
    RegionSatisfiesContract book sponge Contracts src := by
  intro mem a0 a1 fuelIn cs rs hcs hok hlog
  rw [hnc] at hcs
  have hnil : cs = [] := List.eq_nil_of_length_eq_zero hcs
  subst hnil
  exact evalSrc_of_opsBWPEnv src (List.all_eq_true.mp hAll) mem sponge (ContractCallOk Contracts mem)
    a0 a1 fuelIn [] rs (Contracts src.regionId mem a0 a1 []) (hwp mem a0 a1 fuelIn hAll) hok hlog

/-- Direct `evalSrc` refinement lemma for any 0-carry word-only `SP.region` / `SemSrc` via `OpsBWP` + `sop_bvcgen`! -/
theorem evalSrc_of_opsBWP0 (src : SemSrc) (hAll : src.ops.all SOp.noField = true)
    (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (a0 a1 fuelIn : BitVec 64) (rs : List Reply)
    (Spec : BitVec 64 → Prop)
    (hwp : OpsBWP mem sponge CallOk src.ops
      ((ValEnv.empty.set 0 a0).set 1 a1) 2 (fuelIn - BitVec.ofNat 64 src.cost)
      (fun tF _ => Spec (tF.get src.ret)))
    (hok : (evalSrc src a0 a1 fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc src a0 a1 fuelIn [] rs).log, EnvLogOk mem sponge CallOk qr) :
    Spec (evalSrc src a0 a1 fuelIn [] rs).ret :=
  evalSrc_of_opsBWPEnv src (List.all_eq_true.mp hAll) mem sponge CallOk a0 a1 fuelIn [] rs Spec
    (hwp hAll) hok hlog

/-- **Inductive Whole-Book Derivation Theorem (`prove_sembook_all_records`):**
If every region in `book` satisfies `RegionSatisfiesContract` and region IDs are `< 2^64`, then
**every** non-trapping activation record `rec` derivable in `BookSem book mem sponge` satisfies
its region's relational contract `Contracts rec.region.toNat`! -/
theorem prove_sembook_all_records
    (book : SemBook)
    (hIds : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64)
    (sponge : SpongeRel)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (mem : Heap) (rec : SRec)
    (hsem : BookSem book mem sponge rec) :
    ContractCallOk Contracts mem rec := by
  induction hsem with
  | mk r calls hruns _ ih =>
    intro hok
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hIdLt : src.regionId < 2 ^ 64 := hIds src hsrc
    have hToNat : r.region.toNat = src.regionId := by
      rw [← hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hIdLt]
    rw [hToNat, ← hret]
    apply hRegions src hsrc mem r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hst.trans hok)
    intro qr hqr
    refine ⟨hlogOk qr hqr, fun c hcr => ?_⟩
    apply ih c
    rw [← hfilt]
    exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩

/-- **Master Whole-Book Soundness Theorem (`prove_sembook_sound`):**
If every region in `book` satisfies its contract and `checkBookAnchors book entryId = true`,
then any satisfying `BookSem` execution of `entryId` with `status = 0#64` establishes
`Contracts entryId mem rec.arg0 rec.arg1 rec.carry rec.ret`! -/
theorem prove_sembook_sound
    (book : SemBook) (entryId : Nat)
    (hwf : checkBookAnchors book entryId = true)
    (sponge : SpongeRel)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (mem : Heap) (rec : SRec)
    (hsem : BookSem book mem sponge rec)
    (hentry : rec.region = BitVec.ofNat 64 entryId)
    (hok : rec.status = 0#64) :
    Contracts entryId mem rec.arg0 rec.arg1 rec.carry rec.ret := by
  have hUniq : checkUniqueRegionIds book = true := by
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.2
  have hEntryIn : ∃ s ∈ book.srcs, s.regionId = entryId := by
    simp only [checkBookAnchors, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwf
    exact hwf.1.1.2
  obtain ⟨sEnt, hsEnt, hEntEq⟩ := hEntryIn
  have hEntLt : entryId < 2 ^ 64 := hEntEq ▸ uniqueRegionIds_lt hUniq sEnt hsEnt
  have hAll := prove_sembook_all_records book (uniqueRegionIds_lt hUniq) sponge Contracts hRegions mem rec hsem hok
  have hRegNat : rec.region.toNat = entryId := by
    rw [hentry, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEntLt]
  rwa [hRegNat] at hAll

/-- **Compiled Slab-Tables Master Soundness Bridge (`prove_sembook_compiled_ports_sound`):**
Bridges compiled `WordCircuit.Sat` + `FieldSat` + port-link facts (`book_sound_ports`) +
`ChainFact` + `checkBookAnchors book entryId = true` directly to `Contracts entryId`! -/
theorem prove_sembook_compiled_ports_sound
    (book : SemBook) (entryId : Nat)
    (hwf : checkBookAnchors book entryId = true)
    (sponge : SpongeRel)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (mem : Heap)
    (tabs : List (SemSrc × List (Nat → BitVec 64)))
    (comp : SemSrc → Port → Nat → List (BitVec 64))
    (hSat : ∀ l ∈ tableLanes tabs, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hLook : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).lookupExecPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ tableLanes tabs, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hAdj : AdjFact tabs) (hStatic : StaticFact tabs) (_hChain : ChainFact book tabs)
    (hArena : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hLookHash : ∀ l ∈ tableLanes tabs, ∀ p ∈ (compile l.1).lookupHashPorts, (l.2 p.en).getLsbD 0 = true →
      sponge (p.vals.map l.2))
    (hAl : AlignedFact sponge tabs comp) (hTab : TableFact tabs)
    (lRoot : SemSrc × (Nat → BitVec 64)) (hlRoot : lRoot ∈ tableLanes tabs)
    (hEn : lRoot.2 wEn = BitVec.allOnes 64)
    (hEntryId : lRoot.1.regionId = entryId)
    (hStatus : lRoot.2 (compile lRoot.1).statusWord = 0#64) :
    Contracts entryId mem (lRoot.2 wArg0) (lRoot.2 wArg1)
      ((List.range (compile lRoot.1).src.ncarry).map fun i => lRoot.2 (wCarry i))
      (lRoot.2 (compile lRoot.1).ret0Word) := by
  have hCosts : checkBookCosts book = true := by
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.1
  have hsem := book_sound_ports book (checkBookCosts_sound hCosts) mem sponge tabs comp
    hSat hLook hAdj hStatic hArena hLookHash hAl hTab lRoot hlRoot hEn
  obtain ⟨hsrc, hsatRoot, _⟩ := hSat lRoot hlRoot
  obtain ⟨h1, h64⟩ := checkBookCosts_sound hCosts lRoot.1 hsrc
  obtain ⟨hmono, _⟩ := fold_sim2 lRoot.2 lRoot.1.slotBase hEn (tight lRoot.1)
    (initSt lRoot.1.regionId lRoot.1.cost lRoot.1.ncarry, x0) (inv_init _ _ _ h1 h64)
  obtain ⟨_, hs, hg, _⟩ := compile_inv lRoot.1 h1 h64 lRoot.2 hsatRoot
  have hpre : RowsSat (preambleRows lRoot.1.regionId lRoot.1.cost) lRoot.2 :=
    fun r hr => hs r (hg.rows r (hmono.1.1 r hr))
  have hregWord : lRoot.2 wRegion = BitVec.ofNat 64 entryId := by
    rw [(preamble_rows_sound lRoot.1.regionId lRoot.1.cost h64 lRoot.2 hpre).2.1, hEntryId]
  rw [recOfVals_record] at hsem
  exact prove_sembook_sound book entryId hwf sponge Contracts hRegions mem _ hsem hregWord hStatus

/-- **Top-Level `entryCircuit` + Compiled Region Lanes Master Soundness Theorem
(`prove_sembook_entry_circuit_sound`):**
Any satisfying assignment `we` of `entryCircuit book.rootMode obl` and region lanes `lanes` with
`we entryWEn = allOnes`, `we entryWRegion = BitVec.ofNat 64 entryId`, and `we entryWStatus = 0#64`
establishes `Contracts entryId` on `(we entryWArg0, we entryWArg1, [], we entryWRet0)` AND settles
`settled_root` atomically to `post_root`! -/
theorem prove_sembook_entry_circuit_sound
    (book : SemBook) (entryId : Nat) (obl : Bool)
    (hwf : checkBookAnchors book entryId = true)
    (sponge : SpongeRel)
    (Contracts : BookContracts book)
    (hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge Contracts src)
    (mem : Heap)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ book.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true →
      sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (entryCircuit book.rootMode obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, entryRecord.map we = (compile m.1).record.map m.2)
    (hEntryReg : we entryWRegion = BitVec.ofNat 64 entryId)
    (hEntryOk : we entryWStatus = 0#64) :
    Contracts entryId mem (we entryWArg0) (we entryWArg1) [] (we entryWRet0) ∧
    (∀ j < 4, we (entryWSettledRoot j) = we (entryWPostRoot j)) := by
  have hCosts : checkBookCosts book = true := by
    simp only [checkBookAnchors, Bool.and_eq_true] at hwf
    exact hwf.1.1.1.1.1
  have hsem := entry_sound book (checkBookCosts_sound hCosts) mem sponge lanes
    hSat hExec hArena hHash hTable we hwe hRoot
  have hEntRec : recOfVals (entryRecord.map we) =
      ⟨we entryWRegion, we entryWArg0, we entryWArg1, we entryWFuelIn,
       we entryWRet0, we entryWFuelOut, we entryWStatus, []⟩ := by
    simp [recOfVals, entryRecord]
  rw [hEntRec] at hsem
  have hContract := prove_sembook_sound book entryId hwf sponge Contracts hRegions mem _
    hsem hEntryReg hEntryOk
  have ⟨_, _, hSettle, _, _⟩ := entryCircuit_sound book.rootMode obl we hEntrySat
  exact ⟨hContract, fun j hj => by simpa [hEntryOk] using hSettle j hj⟩

/-! ## 7. End-to-End Multi-Region Combat Showcase (`certArenaSumBook`) -/

section Showcase

/-- A 3-region `SemDsl` book exercising:
- `R_0 (entry)`: validates `0 < cnt ≤ 2^depth` (`depth = 2`, so `cnt ≤ 4`), anchors `R_1` via
  `callRow0W 1`, and invokes `R_2` via `callW` to sum certified non-zero table entries;
- `R_1 (cert_loop)`: walks `idx = 0 .. cnt - 1` via `callNextW` asserting every `arrBase[idx].2 > 0`;
- `R_2 (sum_loop)`: reads certified `arrBase[idx]` via `readCertifiedPtrW` and accumulates a running
  checked positive sum via `callNextW` (with `carry = [acc]`). -/
def certLoopProg : SemM (W .u64) := do
  let idx     ← arg0W
  let cnt     ← arg1W
  let arrBase ← carryInW 0
  let z       ← constW 0#64
  let selfId  ← constW 1#64
  let inB     ← (idx <w cnt)
  sem_when inB do
    let (_, val) ← readCertifiedPtrW arrBase idx cnt
    requireLtW z val
    let nextIdx ← addKW idx 1#64
    let more ← (nextIdx <w cnt)
    let _ ← withGuard more (callNextW selfId nextIdx cnt [arrBase])
    return ()
  return cnt

def sumFirstTwoProg : SemM (W .u64) := do
  let arrBase ← arg0W
  let cnt     ← arg1W
  let z       ← constW 0#64
  let one     ← constW 1#64
  let (_, v0) ← readCertifiedPtrW arrBase z cnt
  let has1    ← (one <w cnt)
  let v1 ← sem_if has1 then do
    let (_, x) ← readCertifiedPtrW arrBase one cnt
    return x
  else
    return z
  addW v0 v1

def certRootProg : SemM (W .u64) := do
  let arrBase ← arg0W
  let cnt     ← arg1W
  let z       ← constW 0#64
  let cap     ← constW 4#64
  let sumId   ← constW 2#64
  requireLtW z cnt
  requireLeW cnt cap
  let _ ← callRow0W 1 z cnt [arrBase]
  callW sumId arrBase cnt

def certLoopSrc     : SemSrc := SemM.regionC 1 "cert_loop" 1 1 certLoopProg
def sumFirstTwoSrc  : SemSrc := SemM.region  2 "sum_first_two" 1 sumFirstTwoProg
def certRootSrc     : SemSrc := SemM.region  0 "cert_root" 2 certRootProg

def certArenaSumBook : SemBook :=
  { name := "cert_arena_sum"
  , hashKind := .turboShake12
  , rootMode := .retWord
  , srcs := [certRootSrc, certLoopSrc, sumFirstTwoSrc] }

def certArenaContracts : BookContracts certArenaSumBook
  | 0, mem, arrBase, cnt, [], ret =>
      0 < cnt.toNat ∧ cnt.toNat ≤ 4 ∧
      CertifiedTable mem arrBase cnt.toNat (fun _ v => 0 < v.toNat) ∧
      ret = (mem arrBase).2 + (if 1 < cnt.toNat then (mem (arrBase + 1#64)).2 else 0#64)
  | 1, mem, idx, cnt, [arrBase], _ =>
      cnt.toNat ≤ 4 →
      ∀ j : Nat, idx.toNat ≤ j → j < cnt.toNat →
        0 < (mem (arrBase + BitVec.ofNat 64 j)).2.toNat
  | 2, mem, arrBase, cnt, [], ret =>
      0 < cnt.toNat ∧
      ret = (mem arrBase).2 + (if 1 < cnt.toNat then (mem (arrBase + 1#64)).2 else 0#64)
  | _, _, _, _, _, _ => True

theorem certArenaSumBook_anchors_ok : checkBookAnchors certArenaSumBook 0 = true := by
  decide +kernel

theorem certRoot_satisfies :
    RegionSatisfiesContract certArenaSumBook (fun _ => True) certArenaContracts certRootSrc := by
  apply regionSatisfiesContract_of_bwp0
  intro mem a0 a1 V es₁ h0 h1
  dsimp only [certRootProg]
  sem_bvcgen
  simp_all only [ContractCallOk, certArenaContracts, List.map_cons, List.map_nil]
  have h1Id : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2Id : (2#64 : BitVec 64).toNat = 2 := rfl
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  have h0Nat : (0#64 : BitVec 64).toNat = 0 := rfl
  simp_all only [CertifiedTable, Nat.zero_le, true_implies, implies_true, and_self]

theorem certLoop_satisfies :
    RegionSatisfiesContract certArenaSumBook (fun _ => True) certArenaContracts certLoopSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  rcases cs with _ | ⟨arrBase, _ | _⟩ <;> try simp at hcs
  have hc0 : V 2 = arrBase := hvc 0 (by decide)
  dsimp only [certLoopProg]
  sem_bvcgen
  simp_all only [ContractCallOk, certArenaContracts, List.map_cons, List.map_nil]
  intro hcnt4 j hge hlt
  have hInB : a0.toNat < a1.toNat := by omega
  have hInDec : decide (a0.toNat < a1.toNat) = true := decide_eq_true hInB
  simp_all only [true_implies]
  by_cases hjEq : j = a0.toNat
  · subst hjEq
    have hbv : BitVec.ofNat 64 a0.toNat = a0 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a0.isLt]
    simpa [hbv]
  · have hjGt : a0.toNat + 1 ≤ j := by omega
    have hNextNat : (a0 + 1#64).toNat = a0.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega)]
    have hMore : (a0 + 1#64).toNat < a1.toNat := by omega
    have hMoreDec : decide ((a0 + 1#64).toNat < a1.toNat) = true := decide_eq_true hMore
    have h1Id : (1#64 : BitVec 64).toNat = 1 := rfl
    simp_all only [true_implies, and_self]

theorem sumFirstTwo_satisfies :
    RegionSatisfiesContract certArenaSumBook (fun _ => True) certArenaContracts sumFirstTwoSrc := by
  apply regionSatisfiesContract_of_bwp0
  intro mem a0 a1 V es₁ h0 h1
  dsimp only [sumFirstTwoProg]
  sem_bvcgen
  simp_all only [certArenaContracts, BitVec.add_zero, show (0#64 : BitVec 64).toNat = 0 by rfl,
    show (1#64 : BitVec 64).toNat = 1 by rfl]
  by_cases h1lt : 1 < a1.toNat
  · have hd : decide (1 < a1.toNat) = true := decide_eq_true h1lt
    simp_all
  · have hd : decide (1 < a1.toNat) = false := decide_eq_false h1lt
    simp_all

/-- **End-to-End Multi-Region Showcase Soundness (`certArenaSumBook_sound`):**
Proved modularly per region via `sem_bvcgen` and composed via `prove_sembook_sound`! -/
theorem certArenaSumBook_sound (mem : Heap) (rec : SRec)
    (hsem : BookSem certArenaSumBook mem (fun _ => True) rec)
    (hentry : rec.region = 0#64)
    (hcarry : rec.carry = [])
    (hok : rec.status = 0#64) :
    0 < rec.arg1.toNat ∧ rec.arg1.toNat ≤ 4 ∧
    CertifiedTable mem rec.arg0 rec.arg1.toNat (fun _ v => 0 < v.toNat) ∧
    rec.ret = (mem rec.arg0).2 + (if 1 < rec.arg1.toNat then (mem (rec.arg0 + 1#64)).2 else 0#64) := by
  have h := prove_sembook_sound certArenaSumBook 0 certArenaSumBook_anchors_ok (fun _ => True)
    certArenaContracts
    (by
      intro src hsrc
      simp only [certArenaSumBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      rcases hsrc with rfl | rfl | rfl
      · exact certRoot_satisfies
      · exact certLoop_satisfies
      · exact sumFirstTwo_satisfies)
    mem rec hsem hentry hok
  rw [hcarry] at h
  exact h

/-- Raw `SP.region` verification showcase exercising `sop_bvcgen` directly over `SP` instructions! -/
def rawSpCheckPairSrc : SemSrc := SP.region 0 "raw_sp_check_pair" 1 do
  let one ← SP.const 1#64
  let cap ← SP.const 30#64
  let ptr ← SP.arg0
  let expSum ← SP.arg1
  let (d, v) ← SP.consRead one ptr
  let okD ← SP.ltu d cap
  let badD ← SP.not okD
  SP.trapIf badD
  let s ← SP.add d v
  let diff ← SP.xor s expSum
  let badEq ← SP.neZero diff
  SP.trapIf badEq
  return v

theorem tooth_sop_bvcgen_raw_sp_region (mem : Heap) (sponge : SpongeRel)
    (ptr expSum fuelIn : BitVec 64) (rs : List Reply)
    (hok : (evalSrc rawSpCheckPairSrc ptr expSum fuelIn [] rs).status = 0#64)
    (hlog : ∀ qr ∈ (evalSrc rawSpCheckPairSrc ptr expSum fuelIn [] rs).log,
      EnvLogOk mem sponge (fun _ => True) qr) :
    (mem ptr).1.toNat < 30 ∧
    (mem ptr).1 + (mem ptr).2 = expSum ∧
    (evalSrc rawSpCheckPairSrc ptr expSum fuelIn [] rs).ret = (mem ptr).2 := by
  apply evalSrc_of_opsBWP0 rawSpCheckPairSrc (by decide +kernel) mem sponge (fun _ => True)
    ptr expSum fuelIn rs
    (fun ret => (mem ptr).1.toNat < 30 ∧ (mem ptr).1 + (mem ptr).2 = expSum ∧ ret = (mem ptr).2)
    ?_ hok hlog
  sop_bvcgen
  simp +zetaDelta only [maskOf_not_eq, maskOf_getLsbD_zero, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not, Classical.not_not, xor_eq_zero_iff_eq] at *
  exact ⟨by simpa, by assumption, trivial⟩

end Showcase

end PanZk.Zkvm.SemBookWP

#assert_std_axioms
  PanZk.Zkvm.SemBookWP.estep_log_extends
  PanZk.Zkvm.SemBookWP.evalSOps_log_extends
  PanZk.Zkvm.SemBookWP.certifiedTableRange_merge
  PanZk.Zkvm.SemBookWP.certifiedTable_of_tree_freeze
  PanZk.Zkvm.SemBookWP.tooth_c01_uncertified_depth_overflow
  PanZk.Zkvm.SemBookWP.staticReadsBook_anchors_ok
  PanZk.Zkvm.SemBookWP.unanchoredStaticReadsBook_anchors_rejected
  PanZk.Zkvm.SemBookWP.tooth_h02_dead_guard_row0_rejected
  PanZk.Zkvm.SemBookWP.tooth_h02_peek_without_row0_rejected
  PanZk.Zkvm.SemBookWP.SemBWP.step
  PanZk.Zkvm.SemBookWP.bwp_consReadW
  PanZk.Zkvm.SemBookWP.bwp_readCertifiedPtrW
  PanZk.Zkvm.SemBookWP.bwp_consAllocW
  PanZk.Zkvm.SemBookWP.bwp_hashReadW
  PanZk.Zkvm.SemBookWP.bwp_hashAllocW
  PanZk.Zkvm.SemBookWP.bwp_hash8W
  PanZk.Zkvm.SemBookWP.bwp_callW
  PanZk.Zkvm.SemBookWP.bwp_callNextW
  PanZk.Zkvm.SemBookWP.bwp_callRow0W
  PanZk.Zkvm.SemBookWP.bwp_outlined_call
  PanZk.Zkvm.SemBookWP.ValEnv.get_set_self
  PanZk.Zkvm.SemBookWP.ValEnv.get_set_ne
  PanZk.Zkvm.SemBookWP.envMatches_ofList
  PanZk.Zkvm.SemBookWP.evalSrc_of_opsBWPEnv
  PanZk.Zkvm.SemBookWP.envMatches_pushList
  PanZk.Zkvm.SemBookWP.opsBWPEnv_block
  PanZk.Zkvm.SemBookWP.opsBWP_block_sat
  PanZk.Zkvm.SemBookWP.regionSatisfiesContract_of_bwp
  PanZk.Zkvm.SemBookWP.regionSatisfiesContract_of_opsBWP
  PanZk.Zkvm.SemBookWP.prove_sembook_all_records
  PanZk.Zkvm.SemBookWP.prove_sembook_sound
  PanZk.Zkvm.SemBookWP.prove_sembook_compiled_ports_sound
  PanZk.Zkvm.SemBookWP.prove_sembook_entry_circuit_sound
  PanZk.Zkvm.SemBookWP.certArenaSumBook_sound
  PanZk.Zkvm.SemBookWP.tooth_sop_bvcgen_raw_sp_region
