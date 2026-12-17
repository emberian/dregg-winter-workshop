import PanZk.Zkvm.TransparentOpeningCoins
import PanZk.Zkvm.SemSpGrows

/-! # The opening's entry calls its transcript chain from the arena's state

In an accepted run of the transparent child book, a record of the opening's
entry derives with status `0` (`TransparentDuplex.opening_inputs`). The entry
(`SemVmTranscript.txEntrySrc`, bound and merged) is a fixed head, the
constants and the 13 cells of the start state and the call of the transcript
chain on lane `0`, followed by operations that only add to it
(`SpGrows.Grows`). A status-`0` run passes through the head with status `0`
(`foldl_status`: a non-zero status stays), so the head's equations hold
(`TransparentReplay.run_sat`) and its call is a logged call whose record
derives. `entry_chain` gives that record: region `o + 1`, lane `0`, the 25
words at the state cell, status `0`; `obligations_coins` composes it with
`txPlan_sound` and `TransparentOpeningCoins.coins_eq`. -/

namespace PanZk.Zkvm.TransparentOpeningEntry

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (simple OpsSat OpSat outsSum run_sat opsSat_append opsSat_flatMap cellWord)

set_option autoImplicit false

/-! ## A run's status and log -/

theorem estepX_log (p : ESt × List Dsig.BinField.BinExt320) (op : SOp) : p.1.log <+: (estepX p op).1.log := by
  obtain ⟨es, xs⟩ := p
  cases op <;> simp only [estepX, estep, readOp, allocOp, hashReadOp, hashOp, hashAlOp, callOp, lookOp, peekOp,
    treadOp, trapOp, blockOp, ESt.ask, ESt.push, ESt.pushAll] <;> (try split) <;> (try split) <;>
    simp [List.prefix_append]

theorem estepX_status (p : ESt × List Dsig.BinField.BinExt320) (op : SOp) (h : p.1.status ≠ 0#64) :
    (estepX p op).1.status = p.1.status := by
  obtain ⟨es, xs⟩ := p
  have hr : ∀ c, es.runs c = false := fun c => by simp [ESt.runs, h]
  cases op <;> simp [estepX, estep, readOp, allocOp, hashReadOp, hashOp, hashAlOp, callOp, lookOp, peekOp,
    treadOp, trapOp, blockOp, ESt.ask, ESt.push, ESt.pushAll, hr]

theorem foldl_log : ∀ (ops : List SOp) (p : ESt × List Dsig.BinField.BinExt320), p.1.log <+: (ops.foldl estepX p).1.log
  | [], _ => List.prefix_refl _
  | op :: ops, p => (estepX_log p op).trans (foldl_log ops _)

theorem foldl_status : ∀ (ops : List SOp) (p : ESt × List Dsig.BinField.BinExt320), p.1.status ≠ 0#64 →
    (ops.foldl estepX p).1.status = p.1.status
  | [], _, _ => rfl
  | op :: ops, p, h => by
    rw [List.foldl_cons, foldl_status ops _ (by rw [estepX_status p op h]; exact h), estepX_status p op h]

#assert_std_axioms estepX_log estepX_status foldl_log foldl_status

/-! ## The entry's head -/

open PanZk.Zkvm.SpGrows (Grows grows_bind grows_pure)

/-- Thirteen cells from the cell value `a` under `en`, at value base `nw`. -/
def cells13 (en a nw : Nat) : List SOp :=
  [.consRead en a] ++ (List.range 12).flatMap fun i =>
    [.const (BitVec.ofNat 64 (i + 1)), .add a (nw + 2 + 4 * i), .consRead en (nw + 3 + 4 * i)]

/-- The head of the bound entry: the constants `1`, `o + 1`, `0`, `L` and the state cell `c`
(values `2 .. 6`), the 13 cells of the state (word `m` at `cwId 7 m`), the call of the chain
(value `57`). -/
def headOps (L c o : Nat) : List SOp :=
  [.const 1#64, .const (BitVec.ofNat 64 (o + 1)), .const 0#64, .const (BitVec.ofNat 64 L), .const (BitVec.ofNat 64 c)] ++
    cells13 2 6 7 ++ [.call 2 3 4 5 ((List.range 25).map (cwId 7)) false]

theorem head_run (L c o : Nat) :
    (txEntryHead L (some c) o).run ⟨2, 0, []⟩ =
      ((2, 4, (List.range 25).map (cwId 7), 57), ⟨58, 0, (headOps L c o).reverse⟩) := by
  kernel_rfl

theorem run_bind_eq {α β : Type} (m : SP α) (f : α → SP β) (s : PB) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := rfl

theorem txEntryTail_grows (ar : TxArena) (nq : Nat) (more : List Nat → Nat → Nat → SP Nat)
    (hmore : ∀ a b c, Grows (more a b c)) (o one z : Nat) (st : List Nat) (r : Nat) :
    Grows (txEntryTail ar nq .merged more o one z st r) := by
  unfold txEntryTail
  simp only
  split
  · exact hmore _ _ _
  · exact grows_bind (SpGrows.grows_const _) fun _ => grows_bind (SpGrows.grows_const _) fun _ =>
      grows_bind (SpGrows.grows_consRead _ _) fun x => grows_bind (SpGrows.grows_const _) fun _ =>
      grows_bind (SpGrows.grows_ltu _ _) fun _ => grows_bind (SpGrows.grows_trapIf _) fun _ =>
      grows_bind (SpGrows.grows_callC _ _ _ _ _) fun _ => hmore _ _ _

/-- **The bound entry's operations begin with its head.** -/
theorem entry_ops (L : Nat) (ar : TxArena) (nq c : Nat) (more : List Nat → Nat → Nat → SP Nat)
    (hmore : ∀ a b c, Grows (more a b c)) (o : Nat) :
    ∃ R, (txEntrySrc L ar nq .merged (some c) more o).ops = headOps L c o ++ R := by
  unfold txEntrySrc SP.region
  rw [PanZk.Zkvm.TransparentRun.regionC_ops, run_bind_eq, head_run]
  obtain ⟨X, hX⟩ := (txEntryTail_grows ar nq more hmore o 2 4 ((List.range 25).map (cwId 7)) 57).ops
    ⟨58, 0, (headOps L c o).reverse⟩
  exact ⟨X.reverse, by simp only []; rw [hX, List.reverse_append, List.reverse_reverse]⟩

#assert_std_axioms head_run txEntryTail_grows entry_ops

/-! ## What a status-`0` run of the entry establishes -/

section Sat

variable (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (lg : List (Query × Reply))
  (w : Nat → BitVec 64)

theorem outsSum_cell13 (en a nw i : Nat) :
    outsSum [SOp.const (BitVec.ofNat 64 (i + 1)), .add a (nw + 2 + 4 * i), .consRead en (nw + 3 + 4 * i)] = 4 := rfl

/-- **Thirteen cells.** Under an enabled reader, word `m` of the cells read is word `m` of the cells
from the address. -/
theorem cells13_sat (en a nw : Nat) (hen : en < nw) (ha : a < nw) (hbit : (w en).getLsbD 0 = true)
    (h : OpsSat heap sponge lg w nw (cells13 en a nw)) :
    ∀ m < 26, w (cwId nw m) = cellWord heap (w a) m := by
  have wc : ∀ {x y : Nat}, x = y → w x = w y := fun h => h ▸ rfl
  unfold cells13 at h
  rw [opsSat_append, opsSat_flatMap heap sponge lg w _ 4 (outsSum_cell13 en a nw)] at h
  obtain ⟨h0, hcells⟩ := h
  simp only [OpsSat, OpSat] at h0
  have hc0 := h0.1 hen ha hbit
  have hs : nw + outsSum [SOp.consRead en a] = nw + 2 := rfl
  intro m hm
  by_cases hm0 : m / 2 = 0
  · unfold cellWord cwId
    rw [hm0, BitVec.add_zero]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left hp, hp]; exact hc0.1
    · rw [ite_eq_right (by omega), hp]; exact hc0.2
  · obtain ⟨i, hi⟩ : ∃ i, m / 2 = i + 1 := ⟨m / 2 - 1, by omega⟩
    have hi12 : i < 12 := by omega
    have hc := hcells i hi12
    rw [hs] at hc
    simp only [OpsSat, OpSat, TransparentReplay.outs_const, TransparentReplay.outs_add] at hc
    obtain ⟨hk, hadd, hrd, -⟩ := hc
    have hptr : w (nw + 3 + 4 * i) = w a + BitVec.ofNat 64 (i + 1) := by
      rw [wc (show nw + 3 + 4 * i = nw + 2 + 4 * i + 1 by omega), hadd (by omega) (by omega), hk]
    have hrd' := hrd (by omega) (by omega) hbit
    rw [wc (show nw + 2 + 4 * i + 1 + 1 = nw + 3 + 4 * i + 1 by omega), hptr] at hrd'
    unfold cellWord cwId
    rw [hi]
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp
    · rw [ite_eq_left hp, hp, wc (show nw + 4 * (i + 1) + 0 = nw + 3 + 4 * i + 1 by omega)]; exact hrd'.1
    · rw [ite_eq_right (by omega), hp, wc (show nw + 4 * (i + 1) + 1 = nw + 2 + 4 * i + 1 + 1 + 1 by omega)]
      exact hrd'.2

end Sat

theorem headOps_simple (L c o : Nat) : (headOps L c o).all simple = true := by
  simp [headOps, cells13, simple]

theorem outsSum_cells13 (en a nw : Nat) : outsSum (cells13 en a nw) = 50 := by
  unfold cells13
  rw [TransparentReplay.outsSum_append, TransparentReplay.outsSum_flatMap _ 4 (outsSum_cell13 en a nw)]
  rfl

attribute [local irreducible] SP.regionC txEntrySrc

/-- **The entry calls its transcript chain on the arena's state.** In a book whose sources with
the entry's id `o` are the bound merged entry reading its state at cell `c`, a record of the entry
that derives with status `0` calls the transcript chain (region `o + 1`) on lane `0` with the 25
words of the heap from cell `c` as its state, and that call's record derives with status `0`.

Who discharges the hypotheses: `hsrc` is the book's (its region ids are distinct); `hmore` is
`SpGrows.qpEntryMerged_grows` for the opening's query-phase entry; `hder`, `hreg`, `hstatus` are
the entry's record (`TransparentDuplex.opening_inputs`). -/
theorem entry_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : Nat) (ar : TxArena) (nq c : Nat) (more : List Nat → Nat → Nat → SP Nat) (hmore : ∀ a b c, Grows (more a b c))
    (o : Nat) (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 o →
      src = txEntrySrc L ar nq .merged (some c) more o)
    (r : SRec) (hder : BookSem b heap sponge r) (hreg : r.region = BitVec.ofNat 64 o) (hstatus : r.status = 0#64) :
    ∃ r', BookSem b heap sponge r' ∧ r'.region = BitVec.ofNat 64 (o + 1) ∧ r'.arg0 = 0#64 ∧
      r'.carry = (List.range 25).map (fun m => heapStream heap 0#64 (2 * c + m)) ∧ r'.status = 0#64 := by
  cases hder with
  | mk _ rc hruns hall =>
    obtain ⟨src, hmem, hid, hcl, rs, -, -, hst0, hcalls, hlog⟩ := hruns
    have hs := hsrc src hmem (hid.trans hreg)
    subst hs
    obtain ⟨R, hR⟩ := entry_ops L ar nq c more hmore o
    have hnc : (txEntrySrc L ar nq .merged (some c) more o).ncarry = 0 := by
      unfold txEntrySrc SP.region; exact PanZk.Zkvm.TransparentRun.regionC_ncarry ..
    rw [hnc] at hcl
    unfold evalSrc at hst0 hcalls hlog
    dsimp only at hst0 hcalls hlog
    rw [hR, List.foldl_append] at hst0 hcalls hlog
    generalize hp1 : (headOps L c o).foldl estepX
      (einit (txEntrySrc L ar nq .merged (some c) more o) r.arg0 r.arg1 r.fuelIn r.carry rs, []) = p1
      at hst0 hcalls hlog
    have hs1 : p1.1.status = 0#64 := Classical.byContradiction fun hne => by
      rw [foldl_status R p1 hne] at hst0
      exact hne (hst0.trans hstatus)
    have hpre := foldl_log R p1
    have hlog1 : ∀ q ∈ p1.1.log, ReplyOk heap sponge q := fun q hq => hlog q (hpre.subset hq)
    obtain ⟨-, hlen, -, -, hcond⟩ := run_sat heap sponge (headOps L c o) (headOps_simple L c o)
      (einit (txEntrySrc L ar nq .merged (some c) more o) r.arg0 r.arg1 r.fuelIn r.carry rs) []
    rw [hp1] at hlen hcond
    obtain ⟨-, -, hsat⟩ := hcond hs1 hlog1
    have hl0 : (einit (txEntrySrc L ar nq .merged (some c) more o) r.arg0 r.arg1 r.fuelIn r.carry rs).vals.length = 2 := by
      show ([r.arg0, r.arg1] ++ r.carry).length = 2
      rw [List.length_append, List.length_eq_zero_iff.mp hcl]; rfl
    rw [hl0] at hsat
    unfold headOps at hsat
    rw [opsSat_append, opsSat_append] at hsat
    obtain ⟨⟨hk, hcells⟩, hcall⟩ := hsat
    simp only [OpsSat, OpSat, TransparentReplay.outs_const] at hk
    obtain ⟨h2, h3, h4, h5, h6, -⟩ := hk
    have hb2 : (p1.1.v 2).getLsbD 0 = true := by rw [h2]; decide
    have hc := cells13_sat heap sponge p1.1.log p1.1.v 2 6 7 (by decide) (by decide) hb2 hcells
    rw [TransparentReplay.outsSum_append, outsSum_cells13,
      show outsSum [SOp.const 1#64, SOp.const (BitVec.ofNat 64 (o + 1)), SOp.const 0#64, SOp.const (BitVec.ofNat 64 L),
        SOp.const (BitVec.ofNat 64 c)] = 5 from rfl] at hcall
    simp only [OpsSat, OpSat] at hcall
    obtain ⟨f, rep, hmemq, hrep, -⟩ := hcall.1 (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by
        simp only [List.mem_map, List.mem_range] at hi
        obtain ⟨m, hm, rfl⟩ := hi
        unfold cwId; omega) hb2
    have hcarry : ((List.range 25).map (cwId 7)).map p1.1.v =
        (List.range 25).map (fun m => heapStream heap 0#64 (2 * c + m)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro m hm
      simp only [Function.comp_apply]
      rw [hc m (by have := List.mem_range.mp hm; omega), h6, cellWord_ofNat]
    refine ⟨⟨p1.1.v 3, p1.1.v 4, p1.1.v 5, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64,
      ((List.range 25).map (cwId 7)).map p1.1.v⟩, hall _ ?_, by simp only [h3], by simp only [h4], hcarry, hrep⟩
    rw [← hcalls]
    exact List.mem_filterMap.mpr ⟨_, hpre.subset hmemq, rfl⟩


#assert_std_axioms cells13_sat headOps_simple outsSum_cells13 entry_chain

/-! ## The open lemma `coins` from the derivation -/

open PanZk.Zkvm.TransparentOpening (openingChecked planChecked coinsChecked shapeChecked openingPlan openingBook
  stateWord rootWord claimWord bindProg bindPairs planChecked_facts)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

theorem openingChecked_facts (r : Row) (p : TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : openingChecked r p srcs base = true) :
    planChecked p = true ∧ coinsChecked r p = true ∧ shapeChecked r p = true ∧
      ∀ i (hi : i < srcs.length), srcs[i].regionId = base + i := by
  simp only [openingChecked, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  have := h4 (srcs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
  simpa using this

attribute [local irreducible] TransparentEmit.driverSrc TransparentReplay.replaySrc TransparentRun.runSrc
  TransparentReplay.finishSrc

/-- The book's source whose id is that of the opening's `i`-th region is that region. -/
theorem book_opening_at (steps : List Step) (calls : List (Nat × Bool)) (op : Opening)
    (hids : ∀ i (hi : i < op.book.srcs.length), op.book.srcs[i].regionId = 4 + nRegions steps + i)
    (hsize : nRegions steps + 4 + op.book.srcs.length < 2 ^ 64) (i : Nat) (hi : i < op.book.srcs.length) :
    ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (4 + nRegions steps + i) →
      src = op.book.srcs[i] := by
  have hdense : ∀ s ∈ op.book.srcs, 4 + nRegions steps ≤ s.regionId ∧
      s.regionId < 4 + nRegions steps + op.book.srcs.length := fun s hs => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    rw [hids j hj]; omega
  intro src hsrc hid
  have hlt := TransparentDriver.book_regionId steps calls op hdense src hsrc
  have heq : src.regionId = 4 + nRegions steps + i := by
    have := congrArg BitVec.toNat hid
    rwa [TransparentReplay.toNat_small _ (by omega), TransparentReplay.toNat_small _ (by omega)] at this
  rcases TransparentDriver.mem_book steps calls op src hsrc with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | hs
  · rw [TransparentDriver.driverSrc_regionId] at heq; omega
  · rw [TransparentRun.runSrc_regionId] at heq; omega
  · rw [TransparentReplay.replaySrc_regionId] at heq; omega
  · rw [TransparentReplay.finishSrc_regionId] at heq; omega
  · rw [TransparentRun.runSrc_regionId] at heq; omega
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    rw [hids j hj] at heq
    have : j = i := by omega
    subst this
    rfl

theorem qpStages_length (r : Row) (p : TxPlan) : (SemVmQueryPhase.qpStages r p).length = r.folds.length := by
  simp [SemVmQueryPhase.qpStages]

theorem openingBook_src0 (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[0]? = some (txEntrySrc (openingPlan r).lanes.length (openingPlan r).arena
      (openingPlan r).nq .merged (some (SemVmQueryPhase.spCell (openingPlan r).arena r.folds.length))
      (SemVmQueryPhase.qpEntryMerged (TransparentOpening.paramsWordsOf desc) (openingPlan r).arena
        (SemVmQueryPhase.qpStages r (openingPlan r)) (SemVmQueryPhase.fcShape r (openingPlan r))
        (SemVmQueryPhase.fdShape r (openingPlan r)) r.powBits {} o) o) := by
  rw [← qpStages_length r (openingPlan r)]
  unfold openingBook SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rfl

theorem openingBook_src1 (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[1]? = some (txSrc (openingPlan r).lanes.length (openingPlan r).bits
      (openingPlan r).powBits (openingPlan r).table {} o) := by
  unfold openingBook SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rfl

/-- **The opening's transcript chain, from the derivation.** For the book the emitter writes
(`hop`, `hchk`), in an accepted run over the real sponge (`hder`, `hreg`, `hsel`, `hstatus`), the
opening's plan passes the emitter's checks and its transcript chain meets `TxCalls` over the real
sponge from the 25 words at the arena's state cell.

Who discharges the hypotheses: `hop` and `hchk` are how `TransparentEmit.emit` builds and checks
the book; `hder`, `hreg`, `hsel`, `hstatus` as in `TransparentDuplex.driver_sound_real`. -/
theorem opening_chain (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    planChecked (openingPlan r) = true ∧ coinsChecked r (openingPlan r) = true ∧ shapeChecked r (openingPlan r) = true ∧
      TxCalls (realSponge 12 0x1F) heap (openingPlan r).stream (openingPlan r).arena (openingPlan r).chals
        (BitVec.ofNat 64 (if (openingPlan r).bits = 0 then 0 else 2 ^ (openingPlan r).bits - 1))
        (BitVec.ofNat 64 (if (openingPlan r).powBits = 0 then 0 else 2 ^ (openingPlan r).powBits - 1))
        (openingPlan r).lanes ((List.range 25).map fun j => heapStream heap 0#64 (stateWord r + j)) := by
  obtain ⟨-, -, -, f, ret, fuel, hent⟩ := TransparentDuplex.opening_inputs steps calls op rootPos claimOff r.bitVars
    (stateWord r) (rootWord r) (claimWord r) (by rw [hop]) hchk heap 12 0x1F r0 hder hreg hsel hstatus
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨hplan, hco, hsh, hids⟩ := openingChecked_facts _ _ _ _ hoc
  have hb := book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have hlen : 2 ≤ (openingBook r desc (4 + nRegions steps)).srcs.length := by
    have h1 := openingBook_src1 r desc (4 + nRegions steps)
    rw [List.getElem?_eq_some_iff] at h1
    obtain ⟨h, -⟩ := h1
    omega
  have e0 := openingBook_src0 r desc (4 + nRegions steps)
  have e1 := openingBook_src1 r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e0 e1
  obtain ⟨_, e0⟩ := e0
  obtain ⟨_, e1⟩ := e1
  -- the entry's record calls the chain on the arena's state
  have hentry : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (4 + nRegions steps) →
      src = txEntrySrc (openingPlan r).lanes.length (openingPlan r).arena (openingPlan r).nq .merged
        (some (SemVmQueryPhase.spCell (openingPlan r).arena r.folds.length))
        (SemVmQueryPhase.qpEntryMerged (TransparentOpening.paramsWordsOf desc) (openingPlan r).arena
          (SemVmQueryPhase.qpStages r (openingPlan r)) (SemVmQueryPhase.fcShape r (openingPlan r))
          (SemVmQueryPhase.fdShape r (openingPlan r)) r.powBits {} (4 + nRegions steps)) (4 + nRegions steps) := by
    intro src hs hid
    have := hb 0 (by rw [hop]; omega) src hs (by rw [Nat.add_zero]; exact hid)
    rw [this]
    simp only [hop]
    exact e0
  obtain ⟨r', hder', hreg', harg', hcar', hst'⟩ := entry_chain _ heap _ _ _ _ _ _
    (fun a b c => SpGrows.qpEntryMerged_grows _ _ _ _ _ _ _ _ a b c) _ hentry _ hent rfl rfl
  have htx : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (4 + nRegions steps + 1) →
      src = txSrc (openingPlan r).lanes.length (openingPlan r).bits (openingPlan r).powBits (openingPlan r).table {}
        (4 + nRegions steps) := by
    intro src hs hid
    have := hb 1 (by rw [hop]; omega) src hs hid
    rw [this]
    simp only [hop]
    exact e1
  obtain ⟨hC, h16, hne, hn, -⟩ := planChecked_facts _ hplan
  have hcalls := SemVmTranscript.txPlan_sound _ heap _ (openingPlan r) (SemVmTranscript.txPlan_table ..)
    (4 + nRegions steps) htx h16 (SemVmTranscript.txPlan_oBase_even ..) hne hn _ r' hder' hreg' harg' hcar' hst'
  refine ⟨hplan, hco, hsh, ?_⟩
  have e : (List.range 25).map (fun m => heapStream heap 0#64 (2 * SemVmQueryPhase.spCell (openingPlan r).arena
      r.folds.length + m)) = (List.range 25).map fun j => heapStream heap 0#64 (stateWord r + j) := rfl
  rw [← e]
  exact hcalls


/-- **The open lemma `coins`, from the derivation**: from any sponge state whose lanes are the 25
words at the arena's state cell, the coins the bound verifier draws on the proof the arena holds
are the arena's copies (`coinsAt`). Hypotheses as `opening_chain`'s. -/
theorem obligations_coins (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec = heapStream heap 0#64 (stateWord r + j)) :
    Dsig.Spine.BinPcsVerify.coinsBound r (TransparentOpeningSound.arenaProof r heap) (TransparentOpeningSound.resumed ks) =
      TransparentOpeningSound.coinsAt r (heapStream heap 0#64) := by
  obtain ⟨hplan, hco, -, hcalls⟩ := opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel
    hstatus
  refine TransparentOpeningCoins.coins_eq r heap ks _ (fun j hj => ?_) hplan hco hcalls
  show (Dsig.Emit.getLaneKs ks j).toBitVec = _
  rw [hks j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

open PanZk.Zkvm.TransparentOpeningSound (Obligations verifyBound_of_obligations digestW claimAt extW_congr
  flatMap_congr arenaProof resumed coinsAt)
open Dsig.Spine.BinPcsVerify (verifyBound)
open PanZk.Zkvm.TransparentDuplex (perm stateOf)

/-- **The child's opening, stated on the parent's words.** For the book the emitter writes
(`bookChecked`), whose binding step is `bindProg (bindPairs ..)` on the opening's state, root and
claim words of row `r` and whose opening is `openingBook r desc (4 + nRegions steps)` with its plan
and row, in an accepted run over the real sponge, with `A` and `E` the absorbed and exports
streams: when the open lemmas hold of the arena (`Obligations`: the nonce, the field half and the
query phase), the bound verifier accepts the proof the arena holds, against the six words of `A`
from `rootPos` as the commitment root and the claim the closing step exported (`r.bitVars`
coordinates and the value, six words apart from `claimOff`), resuming from any sponge state whose
lanes are the state of the duplex run of `calls` on `A` under Keccak-p[1600, 12]. The proof's
shape, its coins and the grinding coin come from the derivation (`obligations_shape`,
`obligations_coins`, `powWord_clear`). Who discharges the hypotheses: `hop` and `hchk` are how
`TransparentEmit.emit` builds and checks the book; `hder`, `hreg`, `hsel`, `hstatus` as in
`TransparentDuplex.driver_sound_real`; `hobl` the open lemmas, from the opening's entry
derivation that `opening_inputs` gives. -/
theorem opening_accepts (steps : List TransparentEmit.Step) (calls : List (Nat × Bool))
    (op : TransparentEmit.Opening) (r : Row) (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), TransparentOpening.openingBook r desc (4 + TransparentEmit.nRegions steps),
      openingPlan r, r⟩)
    (hchk : TransparentEmit.bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : PanZk.Zkvm.SemVmRefine.SRec)
    (hder : PanZk.Zkvm.SemVmRefine.BookSem (TransparentEmit.book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (hobl : Obligations r heap) (ks : Dsig.Emit.KeccakState)
    (hks : ∀ j < 25, (Dsig.Emit.getLaneKs ks j).toBitVec =
      (TransparentDuplex.stateOf (perm 12) calls (heapStream heap (heap r0.arg0).1)).getD j 0#64) :
    verifyBound r (digestW (heapStream heap (heap r0.arg0).1) rootPos)
      [claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars] (arenaProof r heap)
      (resumed ks) = .ok () := by
  obtain ⟨hS, hR, hC, -⟩ := TransparentDuplex.opening_inputs steps calls op rootPos claimOff r.bitVars
    (stateWord r) (rootWord r) (claimWord r) (by rw [hop]) hchk heap 12 0x1F r0 hder hreg hsel hstatus
  have hroot : digestW (heapStream heap (heap r0.arg0).1) rootPos = digestW (heapStream heap 0#64) (rootWord r) := by
    unfold digestW
    exact flatMap_congr _ _ _ fun i hi => by rw [hR i (List.mem_range.mp hi)]
  have hclaim : claimAt (heapStream heap (heap (r0.arg0 + 1#64)).1) claimOff 6 r.bitVars =
      claimAt (heapStream heap 0#64) (claimWord r) 5 r.bitVars := by
    unfold claimAt
    congr 1
    · apply List.map_congr_left
      intro j hj
      exact (extW_congr _ _ _ _ fun k hk => (hC j (by have := List.mem_range.mp hj; omega) k hk)).symm
    · exact (extW_congr _ _ _ _ fun k hk => (hC r.bitVars (Nat.le_refl _) k hk)).symm
  rw [hroot, hclaim]
  obtain ⟨hplan, hco, hsh, hcalls⟩ := opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel
    hstatus
  exact verifyBound_of_obligations r heap (resumed ks) (TransparentOpeningCoins.obligations_shape r heap hsh)
    (obligations_coins steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus ks
      fun j hj => by rw [hks j hj, hS j hj])
    (TransparentOpeningCoins.powWord_clear r heap _ hplan hco hcalls) hobl

#assert_std_axioms openingChecked_facts book_opening_at qpStages_length openingBook_src0 openingBook_src1
  opening_chain obligations_coins opening_accepts

end PanZk.Zkvm.TransparentOpeningEntry
