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

end PanZk.Zkvm.TransparentOpeningEntry
