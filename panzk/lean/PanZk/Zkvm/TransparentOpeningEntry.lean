import PanZk.Zkvm.TransparentOpeningCoins
import PanZk.Zkvm.SemSpTri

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
  obtain ⟨X, hX, -, -⟩ := (txEntryTail_grows ar nq more hmore o 2 4 ((List.range 25).map (cwId 7)) 57).ops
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

/-! ## The entry's tail, by the values of its operations

The operations after the head are the tail's (`txEntryTail` with the head's constants `1`, `0`,
the state's words and the chain's value), numbered from `58`. `entry_tri` gives the valuation of a
status-`0` run of the entry (its heap, sponge, log and values, `SpTri.Env`): every logged reply is
allowed, every logged call's record derives, and every triple of the tail from `58` holds. -/

open PanZk.Zkvm.SpTri (Env Tri Mono tri_seq tri_bind tri_conseq tri_frame tri_grows tri_assume tri_ite tri_ret
  tri_const tri_trapIf tri_arenaWordsAt tri_neqWords tri_neqWords_lt tri_orAll)

theorem tri_txEntryTail (E : Env) (ar : TxArena) (nq : Nat) (more : List Nat → Nat → Nat → SP Nat) (o one z : Nat)
    (st : List Nat) (r : Nat) (Q : Nat → Nat → Nat → Prop)
    (hmore : ∀ a b c, Tri E (fun _ _ => True) (more a b c) Q) :
    Tri E (fun _ _ => True) (txEntryTail ar nq .merged more o one z st r) Q := by
  have t : Mono fun _ _ => True := fun _ _ _ _ _ _ h => h
  unfold txEntryTail
  simp only
  split
  · exact hmore _ _ _
  · exact tri_seq E (SpGrows.grows_const _) t fun _ => tri_seq E (SpGrows.grows_const _) t fun _ =>
      tri_seq E (SpGrows.grows_consRead _ _) t fun _ => tri_seq E (SpGrows.grows_const _) t fun _ =>
      tri_seq E (SpGrows.grows_ltu _ _) t fun _ => tri_seq E (SpGrows.grows_trapIf _) t fun _ =>
      tri_seq E (SpGrows.grows_callC _ _ _ _ _) t fun _ => hmore _ _ _

/-- **The valuation of a status-`0` run of the bound entry.** In a book whose sources with the
entry's id `o` are the bound merged entry, a record of the entry that derives with status `0` has a
valuation with the book's heap and sponge whose logged replies are allowed and whose logged calls'
records derive, under which every triple of the entry's tail from the counters `58` and `0`
holds. -/
theorem entry_tri (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : Nat) (ar : TxArena) (nq c : Nat) (more : List Nat → Nat → Nat → SP Nat)
    (o : Nat) (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 o →
      src = txEntrySrc L ar nq .merged (some c) more o)
    (r : SRec) (hder : BookSem b heap sponge r) (hreg : r.region = BitVec.ofNat 64 o) (hstatus : r.status = 0#64) :
    ∃ E : Env, E.heap = heap ∧ E.sponge = sponge ∧ (∀ q ∈ E.log, ReplyOk heap sponge q) ∧
      (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
        BookSem b heap sponge ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) ∧
      ∀ Q : Nat → Nat → Nat → Prop, Tri E (fun _ _ => True)
        (txEntryTail ar nq .merged more o 2 4 ((List.range 25).map (cwId 7)) 57) Q → ∃ a n e, Q a n e := by
  obtain ⟨src, hmem, hid, -, E, hE1, hE2, hlog, hcalls, -, hsat⟩ := SpTri.src_sat b heap sponge r hder hstatus
  have hs := hsrc src hmem (hid.trans hreg)
  subst hs
  refine ⟨E, hE1, hE2, hlog, hcalls, fun Q hQ => ?_⟩
  obtain ⟨X, hX, -, -, hsX, qX⟩ := hQ ⟨58, 0, (headOps L c o).reverse⟩
  have hops : (txEntrySrc L ar nq .merged (some c) more o).ops = headOps L c o ++ X.reverse := by
    unfold txEntrySrc SP.region
    rw [PanZk.Zkvm.TransparentRun.regionC_ops, run_bind_eq, head_run]
    simp only []
    rw [hX, List.reverse_append, List.reverse_reverse]
  have hnc : (txEntrySrc L ar nq .merged (some c) more o).ncarry = 0 := by
    unfold txEntrySrc SP.region; exact PanZk.Zkvm.TransparentRun.regionC_ncarry ..
  obtain ⟨hhx, hh0⟩ := SpTri.all_simple_X _ (headOps_simple L c o)
  have hsimple : (txEntrySrc L ar nq .merged (some c) more o).ops.all SpGrows.simpleX = true := by
    rw [hops, List.all_append, hhx, List.all_reverse, hsX]; rfl
  obtain ⟨-, hs⟩ := hsat hsimple
  rw [hops, hnc, SpTri.opsSatX_append, hh0] at hs
  have h56 : 2 + 0 + outsSum (headOps L c o) = 58 := by
    unfold headOps
    rw [TransparentReplay.outsSum_append, TransparentReplay.outsSum_append, outsSum_cells13]; rfl
  rw [h56] at hs
  exact ⟨_, _, _, qX hs.2 trivial⟩

#assert_std_axioms tri_txEntryTail entry_tri

/-! ## The open lemma `nonce` from the entry's values

With no grinding, the entry reads the arena's nonce word (`arenaWordsAt one fd.noncePos 1`),
compares it with `0` (`neqWords nw [z]`), and traps on the `or` of its checks. In a status-`0` run
the trap's condition is clear, so every disjunct is (`SpTri.tri_orAll`), so the nonce word is `0`. -/

open PanZk.Zkvm.SemVmQueryPhase (qpEntryMerged QpStage FcShape FdShape)

/-- What the entry has established before its stage loop: the constants `1` and `0` and the
statement check's value. -/
def NInv (E : Env) (one z badD : Nat) (n _e : Nat) : Prop :=
  one < n ∧ z < n ∧ badD < n ∧ E.w one = 1#64 ∧ E.w z = 0#64

theorem nInv_mono (E : Env) (one z badD : Nat) : Mono (NInv E one z badD) :=
  fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5⟩ => ⟨by omega, by omega, by omega, h4, h5⟩

set_option maxHeartbeats 1000000 in
/-- **The entry checks the nonce**: a run of the bound query-phase entry with no grinding whose
operations hold leaves the heap's word `fd.noncePos` from cell `0` at `0`. -/
theorem qpEntryMerged_nonce (E : Env) (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage)
    (fs : FcShape) (fd : FdShape) (powBits : Nat) (o : Nat) (sp : List Nat) (kk r : Nat) :
    Tri E (fun _ _ => True) (qpEntryMerged pws ar sts fs fd powBits {} o sp kk r)
      (fun _ _ _ => powBits = 0 → heapStream E.heap 0#64 fd.noncePos = 0#64) := by
  unfold qpEntryMerged
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  dsimp only
  have hm0 : Mono fun n _ => one < n ∧ z < n ∧ E.w one = 1#64 ∧ E.w z = 0#64 :=
    fun _ _ _ _ h _ ⟨h1, h2, h3, h4⟩ => ⟨by omega, by omega, h3, h4⟩
  refine tri_conseq E (P := fun n _ => one < n ∧ z < n ∧ E.w one = 1#64 ∧ E.w z = 0#64) ?_
    (fun n _ ⟨⟨_, hz, h1⟩, hn, h0⟩ => ⟨by omega, by omega, h1, h0⟩) fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hm0 fun dc => ?_
  refine tri_seq E (SpGrows.readCells_grows ..) hm0 fun dw => ?_
  refine tri_seq E (SpGrows.stmtWords_grows ..) hm0 fun sw => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (tri_neqWords_lt E dw sw) _ hm0) (fun _ _ h => ⟨trivial, h⟩)
    fun _ _ _ h => h) fun badD => ?_
  have hm1 := nInv_mono E one z badD
  refine tri_conseq E (P := NInv E one z badD) ?_ (fun n _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h3, h1, h4, h5⟩)
    fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hm1 fun nc => ?_
  refine tri_seq E (SpGrows.grows_consRead ..) hm1 fun x => ?_
  obtain ⟨_, pFC⟩ := x
  dsimp only
  refine tri_seq E (SpGrows.grows_const _) hm1 fun qOn => ?_
  refine tri_seq E (SpGrows.runFieldHalf_grows ..) hm1 fun _ => ?_
  refine tri_seq E (SpGrows.grows_const _) hm1 fun pPrev => ?_
  refine tri_seq E (by
    grows
    all_goals first | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows ..) hm1 fun lp => ?_
  refine tri_ite E _ (fun hc => ?_) fun hc => ?_
  · refine tri_bind E (tri_conseq E (tri_frame E (tri_assume E ((E.w one).getLsbD 0 = true)
        (SpGrows.arenaWordsAt_grows ..) fun hen => tri_arenaWordsAt E one fd.noncePos 1 hen) _ hm1)
      (fun n _ h => ⟨⟨by rw [h.2.2.2.1]; rfl, h.1⟩, h⟩) fun _ _ _ h => h) fun nw => ?_
    have hm3 : Mono fun n e => NInv E one z badD n e ∧ nw.length = 1 ∧ (∀ x ∈ nw, x < n) ∧
        E.w (nw.getD 0 0) = heapStream E.heap 0#64 fd.noncePos :=
      fun n e n' e' h he ⟨h1, h2, h3, h4⟩ => ⟨hm1 n e n' e' h he h1, h2, fun x hx => by have := h3 x hx; omega, h4⟩
    refine tri_conseq E (P := fun n e => NInv E one z badD n e ∧ nw.length = 1 ∧ (∀ x ∈ nw, x < n) ∧
        E.w (nw.getD 0 0) = heapStream E.heap 0#64 fd.noncePos) ?_ (fun n e ⟨⟨_, hl, hx, hw⟩, hI⟩ =>
        ⟨hI, hl, hx, by simpa using hw 0 (by omega)⟩) fun _ _ _ h => h
    refine tri_bind E (tri_conseq E (tri_frame E (tri_neqWords E nw [z]) _ hm3)
      (fun n e h => ⟨fun x hx => ?_, h⟩) fun _ _ _ h => h) fun b => ?_
    · rcases List.mem_append.mp hx with hx | hx
      · exact h.2.2.1 x hx
      · rw [List.mem_singleton.mp hx]; exact h.1.2.1
    have hm4 : Mono fun n e => NInv E one z badD n e ∧ b < n ∧
        ((E.w b).getLsbD 0 = false → heapStream E.heap 0#64 fd.noncePos = 0#64) :=
      fun n e n' e' h he ⟨h1, h2, h3⟩ => ⟨hm1 n e n' e' h he h1, by omega, h3⟩
    refine tri_conseq E (P := fun n e => NInv E one z badD n e ∧ b < n ∧
        ((E.w b).getLsbD 0 = false → heapStream E.heap 0#64 fd.noncePos = 0#64)) ?_
      (fun n e ⟨⟨hb, heq⟩, hI, hl, _, hw⟩ => ⟨hI, hb, fun hb0 => by
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
        have := heq hb0 (x, z) (by simp)
        rw [← hw]
        exact this.trans hI.2.2.2.2⟩) fun _ _ _ h => h
    rw [List.append_assoc, List.singleton_append]
    refine tri_bind E (tri_conseq E (tri_frame E (tri_orAll E _ [b, badD]) _ hm4)
      (fun n e h => ⟨fun x hx => ?_, h⟩) fun _ _ _ h => h) fun bad => ?_
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.2.1
      · rw [List.mem_singleton.mp hx]; exact h.1.2.2.1
    refine tri_bind E (tri_trapIf E _ bad) fun _ => tri_ret E _ fun n e ⟨⟨⟨hba, hz⟩, _, _, hnz⟩, htr⟩ _ =>
      hnz ((hz (htr hba)) b (by simp))
  · refine tri_conseq E (tri_grows E (by
      grows
      all_goals first | exact SpGrows.orAll_grows ..) _ hm1) (fun _ _ h => h) fun _ _ _ _ hp => ?_
    simp [hp] at hc

#assert_std_axioms nInv_mono qpEntryMerged_nonce

/-! ## The field half's calls from the entry's values -/

open PanZk.Zkvm.SpTri (FieldCalls tri_runFieldHalf)

set_option maxHeartbeats 1000000 in
/-- **The entry runs the field half**: a run of the bound query-phase entry whose operations hold
makes the field half's calls (`SpTri.FieldCalls`) from the base after its stage regions, the codeword
table at the cell its header names. -/
theorem qpEntryMerged_field (E : Env) (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage)
    (fs : FcShape) (fd : FdShape) (powBits : Nat) (o : Nat) (sp : List Nat) (kk r : Nat) :
    Tri E (fun _ _ => True) (qpEntryMerged pws ar sts fs fd powBits {} o sp kk r)
      (fun _ _ _ => ∃ p, FieldCalls E (o + 3 + 2 * sts.length) fs fd p) := by
  unfold qpEntryMerged
  have t : Mono fun _ _ => True := fun _ _ _ _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) t fun one => ?_
  refine tri_seq E (SpGrows.grows_const _) t fun z => ?_
  dsimp only
  refine tri_seq E (SpGrows.grows_const _) t fun dc => ?_
  refine tri_seq E (SpGrows.readCells_grows ..) t fun dw => ?_
  refine tri_seq E (SpGrows.stmtWords_grows ..) t fun sw => ?_
  refine tri_seq E (SpGrows.neqWords_grows ..) t fun badD => ?_
  refine tri_seq E (SpGrows.grows_const _) t fun nc => ?_
  refine tri_bind E (tri_conseq E (SpTri.tri_consRead E _ _ _) (fun _ _ h => h)
    fun x n e ⟨_, _, hn, _⟩ => (show x.2 < n by omega)) fun x => ?_
  obtain ⟨_, pFC⟩ := x
  dsimp only
  refine tri_bind E (tri_conseq E (tri_const E _ 1#64) (fun _ _ h => h)
    fun q n e ⟨hp, hn, hw⟩ => (show pFC < n ∧ q < n ∧ E.w q = 1#64 from ⟨by omega, by omega, hw⟩)) fun qOn => ?_
  refine tri_bind E (tri_runFieldHalf E _ fs fd pFC qOn) fun _ => ?_
  have hm : Mono fun _ _ => FieldCalls E (o + 3 + 2 * sts.length) fs fd (E.w pFC) := fun _ _ _ _ _ _ h => h
  refine tri_conseq E (tri_grows E (by
    grows
    all_goals first | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows .. |
      exact SpGrows.arenaWordsAt_grows .. | exact SpGrows.orAll_grows ..) _ hm) (fun _ _ h => h)
    fun _ _ _ h => ⟨_, h⟩

#assert_std_axioms qpEntryMerged_field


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

/-- **The opening's entry, from the derivation.** For the book the emitter writes (`hop`, `hchk`),
in an accepted run over the real sponge (`hder`, `hreg`, `hsel`, `hstatus`), the book's sources with
the opening's base id are the bound merged entry with the opening's query-phase entry
(`qpEntryMerged`, every check on), and a record of it derives with status `0`. -/
theorem opening_entry (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    (∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 (4 + nRegions steps) →
      src = txEntrySrc (openingPlan r).lanes.length (openingPlan r).arena (openingPlan r).nq .merged
        (some (SemVmQueryPhase.spCell (openingPlan r).arena r.folds.length))
        (SemVmQueryPhase.qpEntryMerged (TransparentOpening.paramsWordsOf desc) (openingPlan r).arena
          (SemVmQueryPhase.qpStages r (openingPlan r)) (SemVmQueryPhase.fcShape r (openingPlan r))
          (SemVmQueryPhase.fdShape r (openingPlan r)) r.powBits {} (4 + nRegions steps)) (4 + nRegions steps)) ∧
    ∃ re : SRec, BookSem (book steps calls op) heap (realSponge 12 0x1F) re ∧
      re.region = BitVec.ofNat 64 (4 + nRegions steps) ∧ re.status = 0#64 := by
  obtain ⟨-, -, -, f, ret, fuel, hent⟩ := TransparentDuplex.opening_inputs steps calls op rootPos claimOff r.bitVars
    (stateWord r) (rootWord r) (claimWord r) (by rw [hop]) hchk heap 12 0x1F r0 hder hreg hsel hstatus
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := openingChecked_facts _ _ _ _ hoc
  have hb := book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e0 := openingBook_src0 r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e0
  obtain ⟨h0, e0⟩ := e0
  refine ⟨fun src hs hid => ?_, _, hent, rfl, rfl⟩
  have := hb 0 (by rw [hop]; exact h0) src hs (by rw [Nat.add_zero]; exact hid)
  rw [this]
  simp only [hop]
  exact e0

theorem flatMap_two_length {α β : Type} (f g : α → β) : ∀ l : List α,
    (l.flatMap fun a => [f a, g a]).length = 2 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_two_length f g l, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The opening's source after its stage regions and two field regions is the claims region. -/
theorem openingBook_cols (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 2]? = some (SemVmQueryPhase.colsSrc
      (o + 3 + 2 * r.folds.length + 2) (o + 3 + 2 * r.folds.length + 3) (SemVmQueryPhase.fdShape r (openingPlan r))
      ⟨2 ^ ((SemVmQueryPhase.fcShape r (openingPlan r)).fv + (SemVmQueryPhase.fcShape r (openingPlan r)).lir),
        (SemVmQueryPhase.fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, flatMap_two_length, List.length_zipIdx, qpStages_length]; simp)]
  rw [List.length_append, flatMap_two_length, List.length_zipIdx, qpStages_length]
  simp only [List.length_cons, List.length_nil, show 3 + 2 * r.folds.length + 2 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 2 by omega]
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
  obtain ⟨hentry, re, hent, hre, hres⟩ := opening_entry steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨hplan, hco, hsh, hids⟩ := openingChecked_facts _ _ _ _ hoc
  have hb := book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have hlen : 2 ≤ (openingBook r desc (4 + nRegions steps)).srcs.length := by
    have h1 := openingBook_src1 r desc (4 + nRegions steps)
    rw [List.getElem?_eq_some_iff] at h1
    obtain ⟨h, -⟩ := h1
    omega
  have e1 := openingBook_src1 r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e1
  obtain ⟨_, e1⟩ := e1
  obtain ⟨r', hder', hreg', harg', hcar', hst'⟩ := entry_chain _ heap _ _ _ _ _ _
    (fun a b c => SpGrows.qpEntryMerged_grows _ _ _ _ _ _ _ _ a b c) _ hentry _ hent hre hres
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

/-- **The open lemma `nonce`, from the derivation**: with no grinding, the nonce of the proof the
arena holds is `0`. The opening's entry (`opening_entry`) checks it (`qpEntryMerged_nonce`), and a
status-`0` run of the entry satisfies the check (`entry_tri`). Hypotheses as `opening_chain`'s. -/
theorem obligations_nonce (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    r.powBits = 0 → (TransparentOpeningSound.arenaProof r heap).nonce = 0 := by
  obtain ⟨hentry, re, hent, hre, hres⟩ := opening_entry steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  obtain ⟨E, hE, -, -, -, htri⟩ := entry_tri _ heap _ _ _ _ _ _ _ hentry re hent hre hres
  obtain ⟨_, _, _, h⟩ := htri _ (tri_txEntryTail E _ _ _ _ _ _ _ _ _ fun a b c => qpEntryMerged_nonce E _ _ _ _ _ _ _ a b c)
  intro hp
  have h0 := h hp
  rw [hE] at h0
  show (heapStream heap 0#64 (SemVmQueryPhase.fdShape r (openingPlan r)).noncePos).toNat = 0
  rw [h0]
  rfl

#assert_std_axioms opening_entry obligations_nonce

/-- **The field half's records, from the derivation.** For the book the emitter writes, in an
accepted run over the real sponge, the opening's entry calls each region of the field half (base
`4 + nRegions steps + 3 + 2 · folds`, `SpTri.FieldCallsP`), and each call's record derives with
status `0`. Hypotheses as `opening_chain`'s. -/
theorem opening_field (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ p, SpTri.FieldCallsP (fun k a0 a1 cs => ∃ f ret fuel,
      BookSem (book steps calls op) heap (realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
      (4 + nRegions steps + 3 + 2 * r.folds.length) (SemVmQueryPhase.fcShape r (openingPlan r))
      (SemVmQueryPhase.fdShape r (openingPlan r)) p := by
  obtain ⟨hentry, re, hent, hre, hres⟩ := opening_entry steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  obtain ⟨E, -, -, -, hcalls, htri⟩ := entry_tri _ heap _ _ _ _ _ _ _ hentry re hent hre hres
  obtain ⟨_, _, _, p, h⟩ := htri _ (tri_txEntryTail E _ _ _ _ _ _ _ _ _ fun a b c => qpEntryMerged_field E _ _ _ _ _ _ _ a b c)
  rw [qpStages_length] at h
  exact ⟨p, SpTri.FieldCallsP.mono (fun k a0 a1 cs ⟨f, rep, hmem, hst⟩ =>
    ⟨f, rep.getD 0 0#64, rep.getD 1 0#64, by have h := hcalls _ _ _ _ _ _ hmem; rw [hst] at h; exact h⟩) h⟩

#assert_std_axioms opening_field

/-- **The claims region's lane, from the derivation.** For the book the emitter writes, in an
accepted run over the real sponge, the book's sources with the claims region's id are
`colsSrc` of the opening's shape, and its lane `0` on the first claim's point and lane words (weight
`1`, the codeword table at some cell `p`) derives with status `0`. Hypotheses as
`opening_chain`'s. -/
theorem opening_cols (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    (∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
        BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 2) →
      src = SemVmQueryPhase.colsSrc (4 + nRegions steps + 3 + 2 * r.folds.length + 2)
        (4 + nRegions steps + 3 + 2 * r.folds.length + 3) (SemVmQueryPhase.fdShape r (openingPlan r))
        ⟨2 ^ ((SemVmQueryPhase.fcShape r (openingPlan r)).fv + (SemVmQueryPhase.fcShape r (openingPlan r)).lir),
          (SemVmQueryPhase.fdShape r (openingPlan r)).K⟩ {}) ∧
    ∃ p f ret fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F)
      ⟨BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 2), 0#64,
        BitVec.ofNat 64 (SemVmQueryPhase.fdShape r (openingPlan r)).K, f, ret, fuel, 0#64,
        [BitVec.ofNat 64 ((SemVmQueryPhase.fdShape r (openingPlan r)).points.headD 0),
          BitVec.ofNat 64 ((SemVmQueryPhase.fdShape r (openingPlan r)).lanes.headD 0), 1#64, 0#64, 0#64, 0#64, 0#64, p]⟩ := by
  obtain ⟨p, -, -, ⟨f, ret, fuel, hcols⟩, -⟩ := opening_field steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  refine ⟨fun src hs hid => ?_, p, f, ret, fuel, hcols⟩
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := openingChecked_facts _ _ _ _ hoc
  have hb := book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e := openingBook_cols r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have := hb (3 + 2 * r.folds.length + 2) (by rw [hop]; exact hlt) src hs
    (by rw [show 4 + nRegions steps + (3 + 2 * r.folds.length + 2) = 4 + nRegions steps + 3 + 2 * r.folds.length + 2
      by omega]; exact hid)
  rw [this]
  simp only [hop]
  rw [e]

#assert_std_axioms opening_cols

open PanZk.Zkvm.TransparentOpeningSound (Obligations verifyBound_of_obligations digestW claimAt extW_congr
  flatMap_congr arenaProof resumed coinsAt)
open Dsig.Spine.BinPcsVerify (verifyBound)
open PanZk.Zkvm.TransparentDuplex (perm stateOf)

/-- **The child's opening, stated on the parent's words.** For the book the emitter writes
(`bookChecked`), whose binding step is `bindProg (bindPairs ..)` on the opening's state, root and
claim words of row `r` and whose opening is `openingBook r desc (4 + nRegions steps)` with its plan
and row, in an accepted run over the real sponge, with `A` and `E` the absorbed and exports
streams: when the open lemmas hold of the arena (`Obligations`: the field half and the query
phase), the bound verifier accepts the proof the arena holds, against the six words of `A`
from `rootPos` as the commitment root and the claim the closing step exported (`r.bitVars`
coordinates and the value, six words apart from `claimOff`), resuming from any sponge state whose
lanes are the state of the duplex run of `calls` on `A` under Keccak-p[1600, 12]. The proof's
shape, its coins, the grinding coin and the nonce come from the derivation (`obligations_shape`,
`obligations_coins`, `powWord_clear`, `obligations_nonce`). Who discharges the hypotheses: `hop` and `hchk` are how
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
    (TransparentOpeningCoins.powWord_clear r heap _ hplan hco hcalls)
    (obligations_nonce steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus) hobl

#assert_std_axioms openingChecked_facts book_opening_at qpStages_length openingBook_src0 openingBook_src1
  opening_chain obligations_coins opening_accepts

end PanZk.Zkvm.TransparentOpeningEntry
