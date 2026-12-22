import PanZk.Zkvm.TransparentOpeningEntry

/-! # The opening's query phase from the derivation

Stage `0`'s queries and the calls where the stages' facts (`TransparentOpeningSound.StagesOk`)
start, proved from the derivation of the opening's entry.

* `obligations_queries`: the entry (`SemVmTranscript.txEntryTail`, merged, with the row's queries)
  reads the deduplicated count `K` at `kCell`, traps unless `K` is at most the number of sampled
  queries, and calls the query list's chain (`qSrc`, region `o + 2`) on lane `0` with `arg1 = K`;
  that call's record derives with status `0`, so every lane meets `QFacts`
  (`SemVmTranscript.q_chain_sound`) and the `K` cells from `sCell` hold the sorted,
  deduplicated query words (`queries_sorted`), which are the coins' query indices (`coinsAt`).
* `opening_stages`: the entry's stage loop (`qpEntryMerged_stages`, a `SpTri.tri_forIn` invariant
  `LoopInv`) calls, for every stage `s`, its leaf chain (region `o + 3 + 2 s`) and its climb chain
  (region `o + 4 + 2 s`) with the header words of stage `s` as their carried words (`StageCall`),
  stage `0`'s leaf chain on the count at `kCell`, a later stage's on the count the stage before's
  leaf chain returned; every such call's record derives with status `0`. These records are where
  `StagesOk`'s parts start: the leaf chains give the folds and leaf digests (`leaf0Src`,
  `leafSrc`), the climb chains the roots (`climbSrc`, `qrun_iff_rootFromOpening`).

The entry's head puts the constants `1` and `0` at values `2` and `4` (`TransparentOpeningEntry.
headOps`); `entry_tri_head` is `TransparentOpeningEntry.entry_tri` with them. -/

namespace PanZk.Zkvm.TransparentOpeningQuery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (OpSat maskOf_bit)
open PanZk.Zkvm.SpTri (Env Tri Mono Called tri_bind tri_conseq tri_frame tri_grows tri_const tri_consRead
  tri_trapIf tri_called tri_emit tri_seq tri_ite tri_forIn tri_ret Known)
open PanZk.Zkvm.TransparentOpeningEntry (headOps head_run run_bind_eq)
open PanZk.Zkvm.TransparentOpening (openingChecked queryChecked openingPlan openingBook stateWord rootWord claimWord
  bindProg bindPairs)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false

/-! ## What the emitter decides of the query phase -/

theorem queryChecked_facts (r : Row) (p : TxPlan) (h : queryChecked r p = true) :
    r.folds ≠ [] ∧ r.folds.sum = Dsig.Spine.BinPcsVerify.totalFolds r ∧ (∀ k ∈ r.folds, 1 ≤ k ∧ k ≤ 56) ∧
      (∀ st ∈ SemVmQueryPhase.qpStages r p, 1 ≤ st.h ∧ st.h ≤ 56) ∧ 0 < p.nq ∧ p.nq = r.queries ∧
      p.arena.qW + p.nq < 2 ^ 64 ∧ p.arena.pCell + p.nq < 2 ^ 64 ∧ p.arena.sCell + p.nq + 1 < 2 ^ 64 := by
  simp only [queryChecked, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem openingChecked_query (r : Row) (p : TxPlan) (srcs : List SemSrc) (base : Nat)
    (h : openingChecked r p srcs base = true) : queryChecked r p = true := by
  simp only [openingChecked, Bool.and_eq_true] at h
  exact h.2

/-- **The emitter's query-phase checks, from `bookChecked`.** -/
theorem opening_queryChecked (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true) : queryChecked r (openingPlan r) = true := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  exact openingChecked_query _ _ _ _ hoc

/-! ## The entry's valuation with its head's constants -/

attribute [local irreducible] SP.regionC txEntrySrc

/-- **`TransparentOpeningEntry.entry_tri` with the head's constants**: under the valuation of a
status-`0` run of the bound entry, values `2` and `4` are `1` and `0`, so a triple of the tail may
assume them. -/
theorem entry_tri_head (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (L : Nat) (ar : TxArena) (nq c : Nat) (more : List Nat → Nat → Nat → SP Nat)
    (o : Nat) (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 o →
      src = txEntrySrc L ar nq .merged (some c) more o)
    (r : SRec) (hder : BookSem b heap sponge r) (hreg : r.region = BitVec.ofNat 64 o) (hstatus : r.status = 0#64) :
    ∃ E : Env, E.heap = heap ∧ E.sponge = sponge ∧ (∀ q ∈ E.log, ReplyOk heap sponge q) ∧
      (∀ (k a0 a1 f : BitVec 64) (cs : List (BitVec 64)) (rep : Reply), (Query.call k a0 a1 f cs, rep) ∈ E.log →
        BookSem b heap sponge ⟨k, a0, a1, f, rep.getD 0 0#64, rep.getD 1 0#64, rep.getD 2 0#64, cs⟩) ∧
      ∀ Q : Nat → Nat → Nat → Prop, Tri E (fun n _ => 2 < n ∧ 4 < n ∧ E.w 2 = 1#64 ∧ E.w 4 = 0#64)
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
  obtain ⟨hhx, hh0⟩ := SpTri.all_simple_X _ (TransparentOpeningEntry.headOps_simple L c o)
  have hsimple : (txEntrySrc L ar nq .merged (some c) more o).ops.all SpGrows.simpleX = true := by
    rw [hops, List.all_append, hhx, List.all_reverse, hsX]; rfl
  obtain ⟨-, hs⟩ := hsat hsimple
  rw [hops, hnc, SpTri.opsSatX_append, hh0] at hs
  have h2 : E.w 2 = 1#64 := hs.1.1
  have h4 : E.w 4 = 0#64 := hs.1.2.2.1
  have h56 : 2 + 0 + PanZk.Zkvm.TransparentReplay.outsSum (headOps L c o) = 58 := by
    unfold headOps
    rw [TransparentReplay.outsSum_append, TransparentReplay.outsSum_append, TransparentOpeningEntry.outsSum_cells13]; rfl
  rw [h56] at hs
  exact ⟨_, _, _, qX hs.2 ⟨by show 2 < 58; omega, by show 4 < 58; omega, h2, h4⟩⟩

#assert_std_axioms queryChecked_facts openingChecked_query opening_queryChecked entry_tri_head

/-! ## The entry's call of the query list -/

/-- **The merged entry's tail calls the query list.** With queries sampled (`nq ≠ 0`, below
`2 ^ 64`), a run of the tail whose operations hold has read the count `K` at `kCell`, found it at
most `nq` and made a logged call, with status `0`, of region `o + 2` on lane `0` with `arg1 = K`;
and `more`'s triple, given the count's value, holds after it. -/
theorem tri_txEntryTail_q (E : Env) (ar : TxArena) (nq : Nat) (hnq : nq ≠ 0) (hnq64 : nq < 2 ^ 64)
    (more : List Nat → Nat → Nat → SP Nat) (o one z : Nat) (st : List Nat) (r : Nat) (Q : Nat → Nat → Nat → Prop)
    (hmore : ∀ k, Tri E (fun n _ => k < n ∧ E.w k = (E.heap (BitVec.ofNat 64 ar.kCell)).1) (more st k r) Q) :
    Tri E (fun n _ => one < n ∧ z < n ∧ E.w one = 1#64 ∧ E.w z = 0#64) (txEntryTail ar nq .merged more o one z st r)
      (fun a n e => Q a n e ∧ ¬ nq < (E.heap (BitVec.ofNat 64 ar.kCell)).1.toNat ∧
        Called E (BitVec.ofNat 64 (o + 2)) 0#64 (E.heap (BitVec.ofNat 64 ar.kCell)).1 []) := by
  unfold txEntryTail
  simp only [hnq, ↓reduceIte]
  let K := (E.heap (BitVec.ofNat 64 ar.kCell)).1
  let F : Prop := ¬ nq < K.toNat ∧ Called E (BitVec.ofNat 64 (o + 2)) 0#64 K []
  refine tri_bind E (tri_const E _ _) fun qId => ?_
  refine tri_bind E (tri_const E _ _) fun kc => ?_
  refine tri_bind E (tri_conseq E (tri_consRead E _ one kc) (fun _ _ h => h)
    fun x n e h => (show x.1 < n ∧ one < n ∧ z < n ∧ qId < n ∧ E.w one = 1#64 ∧ E.w z = 0#64 ∧
      E.w qId = BitVec.ofNat 64 (o + 2) ∧ E.w x.1 = K from ?_)) fun x => ?_
  · obtain ⟨⟨⟨⟨h1, h2, h3, h4⟩, hq1, hqw⟩, hk1, hkw⟩, _, hn, hrd⟩ := h
    have hb : (E.w one).getLsbD 0 = true := by rw [h3]; rfl
    refine ⟨by omega, by omega, by omega, by omega, h3, h4, hqw, ?_⟩
    rw [(hrd (by omega) (by omega) hb).1, hkw]
  obtain ⟨k, _⟩ := x
  dsimp only
  refine tri_bind E (tri_const E _ _) fun qc => ?_
  refine tri_bind E (tri_emit E (.ltu qc k) rfl rfl _) fun kq => ?_
  refine tri_bind E (tri_trapIf E _ kq) fun _ => ?_
  refine tri_bind E (tri_conseq E (tri_called E (fun n _ => k < n ∧ ¬ nq < K.toNat ∧
    E.w qId = BitVec.ofNat 64 (o + 2) ∧ E.w z = 0#64 ∧ E.w k = K) (fun _ _ _ _ h _ ⟨h1, h2⟩ =>
    ⟨by omega, h2⟩) one qId z k []) (fun n e h => ?_) fun _ _ _ h => h) fun _ => ?_
  · obtain ⟨⟨⟨⟨hk, h1, hz, hq, hw1, hwz, hwq, hwk⟩, hqc, hqcw⟩, hn, hlt⟩, htr⟩ := h
    rw [show (SOp.ltu qc k).outs = 1 from rfl] at hn
    subst hn
    have hb := htr (by omega)
    have hlt' : qc < kq → k < kq → E.w kq = maskOf (decide ((E.w qc).toNat < (E.w k).toNat)) := hlt
    rw [hlt' (by omega) (by omega), maskOf_bit, hqcw, hwk, PanZk.Zkvm.TransparentReplay.toNat_small nq hnq64,
      decide_eq_false_iff_not] at hb
    exact ⟨⟨by omega, hb, hwq, hwz, hwk⟩, by omega, by omega, by omega, by omega,
      fun i hi => absurd hi List.not_mem_nil, by rw [hw1]; rfl⟩
  refine tri_conseq E (tri_frame E (hmore k) (fun _ _ => F) fun _ _ _ _ _ _ h => h)
    (fun n e ⟨⟨hk, hlt, hwq, hwz, hwk⟩, hc⟩ => ⟨⟨hk, hwk⟩, hlt, ?_⟩) fun _ _ _ h => h
  rw [hwq, hwz, hwk] at hc
  exact hc

#assert_std_axioms tri_txEntryTail_q

/-! ## Stage `0`'s queries -/

open PanZk.Zkvm.TransparentOpeningEntry (opening_entry book_opening_at openingChecked_facts)

theorem openingBook_src2 (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[2]? = some (qSrc (openingPlan r).arena (openingPlan r).nq o) := by
  unfold openingBook SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rfl

/-- **Stage `0`'s queries, from the derivation.** For the book the emitter writes (`hop`, `hchk`),
in an accepted run over the real sponge (`hder`, `hreg`, `hsel`, `hstatus`), the `K` cells from
`sCell` (`K` the count at `kCell`) hold the sorted, deduplicated query indices of the coins the
arena holds. Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_queries (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    TransparentOpeningSound.queryList r heap = Dsig.Spine.BinPcsVerify.dedupSorted
      ((TransparentOpeningSound.coinsAt r (heapStream heap 0#64)).qIdx.mergeSort (· ≤ ·)) := by
  obtain ⟨-, -, -, -, hnq, hnqq, hqW, hpC, hsC⟩ :=
    queryChecked_facts _ _ (opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨hentry, re, hent, hre, hres⟩ := opening_entry steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  obtain ⟨E, hE, -, -, hcalls, htri⟩ := entry_tri_head _ heap _ _ _ _ _ _ _ hentry re hent hre hres
  obtain ⟨_, _, _, -, hK, f, rep, hmem, hst⟩ := htri _ (tri_txEntryTail_q E _ _ (by omega) (by omega) _ _ _ _ _ _
    (fun _ _ _ => True) fun k => tri_conseq E (tri_grows E (SpGrows.qpEntryMerged_grows _ _ _ _ _ _ _ _ _ k _)
      (fun _ _ => True) fun _ _ _ _ _ _ h => h) (fun _ _ _ => trivial) fun _ _ _ _ => trivial)
  rw [hE] at hK hmem
  have hrec := hcalls _ _ _ _ _ _ hmem
  rw [hst] at hrec
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := openingChecked_facts _ _ _ _ hoc
  have hb := book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e2 := openingBook_src2 r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e2
  obtain ⟨h2, e2⟩ := e2
  have hsrcQ : ∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
      BitVec.ofNat 64 (4 + nRegions steps + 2) → src = qSrc (openingPlan r).arena (openingPlan r).nq (4 + nRegions steps) := by
    intro src hs hid
    rw [hb 2 (by rw [hop]; exact h2) src hs hid]
    simp only [hop]
    exact e2
  let K := (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1
  have hF := SemVmTranscript.q_chain_sound _ heap _ (openingPlan r).arena (openingPlan r).nq (4 + nRegions steps)
    hsrcQ hqW hpC hsC K.toNat K.isLt ((openingPlan r).nq - 1) 0 _ (by omega) hrec rfl rfl (by simp [K]) rfl
  have hKle : K.toNat ≤ (openingPlan r).nq := Nat.le_of_not_lt hK
  have hs := SemVmTranscript.queries_sorted heap (openingPlan r).arena (openingPlan r).nq K.toNat hKle
    fun j hj => hF j (Nat.zero_le _) hj
  rw [hnqq] at hs
  exact hs

#assert_std_axioms openingBook_src2 obligations_queries

/-! ## The stages' calls

The entry's stage loop (`qpEntryMerged`) reads stage `s`'s four header cells, calls its leaf chain
(region `o + 3 + 2 s`) and its climb chain (region `o + 4 + 2 s`). Stage `0`'s leaf chain runs on the
count `kk`; a later stage's on the count the stage before's leaf chain returned, and its climb on
the count its own leaf chain returned. -/

/-- A logged call of `k` on `a0, a1` and the carried words `cs` whose reply has status `0` and
returns `ret`. -/
def CalledR (E : Env) (k a0 a1 : BitVec 64) (cs : List (BitVec 64)) (ret : BitVec 64) : Prop :=
  ∃ f rep, (Query.call k a0 a1 f cs, rep) ∈ E.log ∧ rep.getD 2 0#64 = 0#64 ∧ rep.getD 0 0#64 = ret

theorem tri_calledR (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (c k a0 a1 : Nat) (cs : List Nat) :
    Tri E (fun n e => R n e ∧ c < n ∧ k < n ∧ a0 < n ∧ a1 < n ∧ (∀ i ∈ cs, i < n) ∧ (E.w c).getLsbD 0 = true)
      (SP.callC c k a0 a1 cs) (fun a n e => a < n ∧ R n e ∧ CalledR E (E.w k) (E.w a0) (E.w a1) (cs.map E.w) (E.w a)) :=
  tri_conseq E (SpTri.tri_callC E _ c k a0 a1 cs) (fun _ _ h => h) fun a n e ⟨⟨hR', hc, hk, h0, h1, hcs, hb⟩, hn, hsat⟩ => by
    obtain ⟨f, rep, hmem, hst, hret⟩ := hsat hc hk h0 h1 hcs hb
    exact ⟨by omega, hR _ _ _ _ (by omega) (Nat.le_refl _) hR', f, rep, hmem, hst, hret.symm⟩

/-- Word `i` of stage `s`'s header cells. -/
def hv (heap : BitVec 64 → BitVec 64 × BitVec 64) (ar : TxArena) (s i : Nat) : BitVec 64 :=
  heapStream heap 0#64 (2 * (SemVmQueryPhase.qpHdr ar + 4 * s) + i)

/-- **Stage `s`'s calls**, the counts the leaf chains return being `Ks`: stage `0`'s leaf chain on
`Ks 0` with its symbol pointer, queue pointer and fold table (`pFC` for the last stage), a later
stage's on the count `Ks (s - 1)`, the stage before's list and fold table, its own list, symbol
pointer, queue pointer, sent count and fold table, returning `Ks s`; and the climb chain on `Ks s`
with the queue pointer, sibling pointer, sibling count, level `1` and half `2^(h - 1)`. -/
def StageCall (heap : BitVec 64 → BitVec 64 × BitVec 64) (C : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → Prop)
    (CR : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64 → Prop)
    (ar : TxArena) (sts : List SemVmQueryPhase.QpStage) (o : Nat) (pFC : BitVec 64) (Ks : Nat → BitVec 64) (s : Nat) :
    Prop :=
  let pFo := if s + 1 = sts.length then pFC else hv heap ar s 7
  (s = 0 → C (BitVec.ofNat 64 (o + 3)) 0#64 (Ks 0) [hv heap ar 0 4, hv heap ar 0 5, pFo]) ∧
  (0 < s → CR (BitVec.ofNat 64 (o + 3 + 2 * s)) 0#64 (Ks (s - 1))
    [0#64, 0#64, if s = 1 then BitVec.ofNat 64 ar.sCell else hv heap ar (s - 1) 6, hv heap ar (s - 1) 7,
      hv heap ar s 6, hv heap ar s 4, hv heap ar s 5, hv heap ar s 1, pFo] (Ks s)) ∧
  C (BitVec.ofNat 64 (o + 4 + 2 * s)) 0#64 (Ks s)
    [0#64, hv heap ar s 5, hv heap ar s 3, hv heap ar s 2, 1#64, BitVec.ofNat 64 (2 ^ ((sts.getD s default).h - 1))]

theorem stageCall_congr (heap : BitVec 64 → BitVec 64 × BitVec 64) (C CR) (ar : TxArena) (sts) (o : Nat) (pFC : BitVec 64)
    (Ks Ks' : Nat → BitVec 64) (s : Nat) (h : ∀ j ≤ s, Ks' j = Ks j) (hs : StageCall heap C CR ar sts o pFC Ks s) :
    StageCall heap C CR ar sts o pFC Ks' s := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
  · rw [h 0 (by omega)]; exact h1 h0
  · rw [h (s - 1) (by omega), h s (Nat.le_refl _)]; exact h2 h0
  · rw [h s (Nat.le_refl _)]; exact h3

/-- An existential precondition: the operations a program adds do not depend on the witness. -/
theorem tri_ex {α β : Type} [Inhabited α] (E : Env) {P : α → Nat → Nat → Prop} {m : SP β} {Q : β → Nat → Nat → Prop}
    (h : ∀ x, Tri E (P x) m Q) : Tri E (fun n e => ∃ x, P x n e) m Q := by
  intro s
  obtain ⟨X, hX, nX, eX, sX, -⟩ := h default s
  refine ⟨X, hX, nX, eX, sX, fun hsat ⟨x, hp⟩ => ?_⟩
  obtain ⟨X', hX', -, -, -, qX⟩ := h x s
  rw [hX] at hX'
  rw [List.append_cancel_right hX'] at hsat
  exact qX hsat hp

/-- What the stage loop keeps after `i` stages: the entry's constants, its count `kk`, the codeword
table's cell, the loop's previous count (the count the stage before's leaf chain returned), list
and fold table, and every stage so far's calls. -/
def LoopInv (E : Env) (ar : TxArena) (sts : List SemVmQueryPhase.QpStage) (o one z qOn kk pFC : Nat)
    (kkv : BitVec 64) (i : Nat) (b : Nat × Nat × Nat × List Nat) (n _e : Nat) : Prop :=
  ∃ Ks : Nat → BitVec 64, SpTri.Known E [(one, 1#64), (z, 0#64), (qOn, 1#64), (kk, kkv),
      (pFC, (E.heap (BitVec.ofNat 64 (SemVmQueryPhase.qpHdr ar + 4 * sts.length))).2), (b.1, Ks (i - 1)),
      (b.2.1, if i ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (i - 1) 6),
      (b.2.2.1, if i = 0 then 0#64 else hv E.heap ar (i - 1) 7)] n ∧
    Ks 0 = kkv ∧ ∀ s < i, StageCall E.heap (Called E) (CalledR E) ar sts o
      (E.heap (BitVec.ofNat 64 (SemVmQueryPhase.qpHdr ar + 4 * sts.length))).2 Ks s

theorem loopInv_mono (E : Env) (ar sts o one z qOn kk pFC kkv i b) : Mono (LoopInv E ar sts o one z qOn kk pFC kkv i b) :=
  fun _ _ _ _ h _ ⟨Ks, hK, h0, hs⟩ => ⟨Ks, fun p hp => ⟨by have := (hK p hp).1; omega, (hK p hp).2⟩, h0, hs⟩

theorem known_hdr (E : Env) (one hc n e c z : Nat) (hw : List Nat) (h : SpTri.CellsInv E one hc 4 hw n e)
    (hcw : E.w hc = BitVec.ofNat 64 c) :
    ∀ m < 8, hw.getD m z < n ∧ E.w (hw.getD m z) = heapStream E.heap 0#64 (2 * c + m) := by
  obtain ⟨-, -, hlen, hlt, hval⟩ := h
  intro m hm
  have hg : hw.getD m z = hw.getD m 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < hw.length by omega), Option.getD_some]
  rw [hg]
  refine ⟨hlt _ ?_, ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show m < hw.length by omega), Option.getD_some]
    exact List.getElem_mem _
  · rw [hval m (by omega), hcw, SemVmTranscript.cellWord_ofNat]

theorem mem_hdr {α : Type} (f : Nat → α) (L : List α) (m : Nat) (hm : m < 8) :
    f m ∈ (List.range 8).map f ++ L :=
  List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)

open PanZk.Zkvm.SemVmQueryPhase (qpEntryMerged QpStage FcShape FdShape qpHdr) in
set_option maxHeartbeats 2000000 in
/-- **The entry calls every stage's chains**: a run of the bound query-phase entry whose operations
hold, its count `kk` holding `kkv`, makes every stage's calls (`StageCall`), the counts the leaf
chains return starting from `kkv`. -/
theorem qpEntryMerged_stages (E : Env) (pws : List (BitVec 64)) (ar : TxArena) (sts : List QpStage)
    (fs : FcShape) (fd : FdShape) (powBits : Nat) (o : Nat) (sp : List Nat) (kk r : Nat) (kkv : BitVec 64) :
    Tri E (fun n _ => kk < n ∧ E.w kk = kkv) (qpEntryMerged pws ar sts fs fd powBits {} o sp kk r)
      (fun _ _ _ => ∃ Ks : Nat → BitVec 64, Ks 0 = kkv ∧ ∀ s < sts.length, StageCall E.heap (Called E) (CalledR E) ar
        sts o (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2 Ks s) := by
  unfold qpEntryMerged
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  dsimp only
  let B : Nat → Nat → Prop := fun n _ => one < n ∧ z < n ∧ kk < n ∧ E.w one = 1#64 ∧ E.w z = 0#64 ∧ E.w kk = kkv
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨by omega, by omega, by omega, h4, h5, h6⟩
  refine tri_conseq E (P := B) ?_ (fun n _ ⟨⟨⟨hk, hkw⟩, h1, hw1⟩, hn, hw0⟩ => ⟨by omega, by omega, by omega, hw1, hw0, hkw⟩)
    fun _ _ _ h => h
  refine tri_seq E (SpGrows.grows_const _) hB fun dc => ?_
  refine tri_seq E (SpGrows.readCells_grows ..) hB fun dw => ?_
  refine tri_seq E (SpGrows.stmtWords_grows ..) hB fun sw => ?_
  refine tri_seq E (SpGrows.neqWords_grows ..) hB fun badD => ?_
  refine tri_bind E (tri_conseq E (tri_const E _ _) (fun _ _ h => h) fun nc n e h =>
    (show B n e ∧ nc < n ∧ E.w nc = BitVec.ofNat 64 (qpHdr ar + 4 * sts.length) from
      ⟨hB nc e n e (by omega) (Nat.le_refl _) h.1, by omega, h.2.2⟩)) fun nc => ?_
  refine tri_bind E (tri_consRead E _ one nc) fun x => ?_
  obtain ⟨_, pFC⟩ := x
  dsimp only
  let pFCv := (E.heap (BitVec.ofNat 64 (qpHdr ar + 4 * sts.length))).2
  refine tri_bind E (tri_conseq E (tri_const E _ _) (fun _ _ h => h) fun qOn n e h =>
    (show B n e ∧ pFC < n ∧ qOn < n ∧ E.w pFC = pFCv ∧ E.w qOn = 1#64 from ?_)) fun qOn => ?_
  · obtain ⟨⟨⟨hB0, hnc, hncw⟩, hp2, hn, hrd⟩, hq, hqw⟩ := h
    have hb : (E.w one).getLsbD 0 = true := by rw [hB0.2.2.2.1]; rfl
    refine ⟨hB _ e n e (by omega) (Nat.le_refl _) hB0, by omega, by omega, ?_, hqw⟩
    rw [(hrd (by have := hB0.1; omega) (by omega) hb).2, hncw]
  let B2 : Nat → Nat → Prop := fun n e => B n e ∧ pFC < n ∧ qOn < n ∧ E.w pFC = pFCv ∧ E.w qOn = 1#64
  have hB2 : Mono B2 := fun _ _ _ _ h he ⟨h1, h2, h3, h4, h5⟩ => ⟨hB _ _ _ _ h he h1, by omega, by omega, h4, h5⟩
  refine tri_seq E (SpGrows.runFieldHalf_grows ..) hB2 fun _ => ?_
  refine tri_bind E (tri_conseq E (tri_const E _ _) (fun _ _ h => h) fun pPrev n e h =>
    (show B2 n e ∧ pPrev < n ∧ E.w pPrev = BitVec.ofNat 64 ar.sCell from
      ⟨hB2 pPrev e n e (by omega) (Nat.le_refl _) h.1, by omega, h.2.2⟩)) fun pPrev => ?_
  refine tri_bind E (tri_conseq E (tri_forIn E sts.zipIdx _ (LoopInv E ar sts o one z qOn kk pFC kkv) ?_ (kk, pPrev, z, []))
    (fun n e ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, hp, hq, hpw, hqw⟩, hpp, hppw⟩ => ⟨fun _ => kkv, ?_, rfl, fun s hs => absurd hs (by omega)⟩)
    fun b n e h => (show ∃ Ks : Nat → BitVec 64, Ks 0 = kkv ∧ ∀ s < sts.length, StageCall E.heap (Called E) (CalledR E) ar
        sts o pFCv Ks s from ?_)) fun b => ?_
  rotate_left
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h1, h4⟩
    · exact ⟨h2, h5⟩
    · exact ⟨hq, hqw⟩
    · exact ⟨h3, h6⟩
    · exact ⟨hp, hpw⟩
    · exact ⟨h3, h6⟩
    · exact ⟨hpp, by simp [hppw]⟩
    · exact ⟨h2, by simp [h5]⟩
  · obtain ⟨Ks, -, h0, hs⟩ := h
    rw [List.length_zipIdx] at hs
    exact ⟨Ks, h0, hs⟩
  · exact tri_grows E (by
      grows
      all_goals first | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows .. |
        exact SpGrows.arenaWordsAt_grows .. | exact SpGrows.orAll_grows ..) _ fun _ _ _ _ _ _ h => h
  intro i hi b
  have hi' : i < sts.length := by simpa using hi
  have hx : sts.zipIdx[i] = (sts[i], i) := by simp
  rw [hx]
  obtain ⟨kPrev, pPrev', pFprev, bads⟩ := b
  dsimp only
  unfold LoopInv
  refine tri_ex E fun Ks => ?_
  dsimp only
  have hgs : sts.getD i default = sts[i] := by simp [hi']
  refine tri_conseq E (P := fun n e => (E.w one = 1#64 ∧ E.w z = 0#64 ∧ E.w qOn = 1#64) ∧ (Known E _ n ∧ _)) ?_
    (fun n e h => ⟨⟨(h.1 (one, 1#64) (by simp)).2, (h.1 (z, 0#64) (by simp)).2, (h.1 (qOn, 1#64) (by simp)).2⟩, h⟩)
    fun _ _ _ h => h
  refine SpTri.tri_assume E _ (by
    grows
    all_goals first | exact SpGrows.readCells_grows .. | exact SpGrows.neqWords_grows ..) fun ⟨hw1, hwz, hwq⟩ => ?_
  have hb1 : (E.w one).getLsbD 0 = true := by rw [hw1]; rfl
  have hbq : (1#64 : BitVec 64).getLsbD 0 = true := rfl
  refine tri_bind E (SpTri.tri_constK E _ _ _) fun hc => ?_
  refine tri_bind E (tri_conseq E (tri_frame E (SpTri.tri_readCells E one hc 4 hb1) _ (SpTri.known_mono E _ _))
    (fun n e h => ⟨⟨(h.1 (one, 1#64) (by simp)).1, (h.1 (hc, BitVec.ofNat 64 (qpHdr ar + 4 * i)) (by simp)).1⟩, h⟩)
    fun hw n e h =>
      (show Known E ([(hw.getD 0 z, hv E.heap ar i 0), (hw.getD 1 z, hv E.heap ar i 1), (hw.getD 2 z, hv E.heap ar i 2),
        (hw.getD 3 z, hv E.heap ar i 3), (hw.getD 4 z, hv E.heap ar i 4), (hw.getD 5 z, hv E.heap ar i 5),
        (hw.getD 6 z, hv E.heap ar i 6), (hw.getD 7 z, hv E.heap ar i 7)] ++
        [(one, 1#64), (z, 0#64), (qOn, 1#64), (kk, kkv), (pFC, pFCv), (kPrev, Ks (i - 1)),
          (pPrev', if i ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (i - 1) 6),
          (pFprev, if i = 0 then 0#64 else hv E.heap ar (i - 1) 7)]) n ∧ _ from ⟨fun p hp => ?_, h.2.2⟩)) fun hw => ?_
  · have kh := known_hdr E one hc n e _ z hw h.1 (h.2.1 (hc, BitVec.ofNat 64 (qpHdr ar + 4 * i)) (by simp)).2
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact kh _ (by decide)
    · exact h.2.1 p (List.mem_cons_of_mem _ hp)
  refine tri_bind E (SpTri.tri_constK E _ _ _) fun leafId => ?_
  refine tri_bind E (SpTri.tri_constK E _ _ _) fun climbId => ?_
  refine tri_ite E _ (fun h0 => ?_) fun h0 => ?_
  · subst h0
    refine tri_bind E (SpTri.tri_growsK E (SpGrows.grows_shl ..) _ _) fun want => ?_
    refine tri_bind E (SpTri.tri_growsK E (SpGrows.neqWords_grows ..) _ _) fun b1 => ?_
    refine tri_bind E (SpTri.tri_calledK E _ _ qOn leafId z kk
      [hw.getD 4 z, hw.getD 5 z, if 0 + 1 = sts.length then pFC else hw.getD 7 z] 1#64
      (BitVec.ofNat 64 (o + 3 + 2 * 0)) 0#64 kkv
      [hv E.heap ar 0 4, hv E.heap ar 0 5, if 0 + 1 = sts.length then pFCv else hv E.heap ar 0 7]
      (by simp) hbq (by simp) (by simp) (by simp) (by by_cases hl : 0 + 1 = sts.length <;> simp [SpTri.AllIn, hl]))
      fun _ => ?_
    refine tri_bind E (SpTri.tri_constK E _ _ _) fun half0 => ?_
    refine tri_bind E (SpTri.tri_calledK E _ _ qOn climbId z kk [z, hw.getD 5 z, hw.getD 3 z, hw.getD 2 z, one, half0]
      1#64 (BitVec.ofNat 64 (o + 4 + 2 * 0)) 0#64 kkv
      [0#64, hv E.heap ar 0 5, hv E.heap ar 0 3, hv E.heap ar 0 2, 1#64, BitVec.ofNat 64 (2 ^ (sts[0].h - 1))]
      (by simp) hbq (by simp) (by simp) (by simp) (by simp [SpTri.AllIn])) fun _ => ?_
    refine tri_ite E _ (fun h => absurd h (by omega)) fun _ => ?_
    refine tri_ret E _ fun n e ⟨hK, ⟨⟨⟨hF0, hFs⟩, hleaf⟩, hclimb⟩⟩ => ⟨_, rfl, Ks, fun p hp => ?_, hF0, fun s hs => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hK (one, 1#64) (by simp)
      · exact hK (z, 0#64) (by simp)
      · exact hK (qOn, 1#64) (by simp)
      · exact hK (kk, kkv) (by simp)
      · exact hK (pFC, pFCv) (by simp [pFCv])
      · refine ⟨(hK (kk, kkv) (by simp)).1, ?_⟩
        show E.w kk = Ks 0
        rw [hF0]; exact (hK (kk, kkv) (by simp)).2
      · have := hK (pPrev', if 0 ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (0 - 1) 6) (by simp)
        exact ⟨this.1, by simpa using this.2⟩
      · have := hK (hw.getD 7 z, hv E.heap ar 0 7) (by simp)
        exact ⟨this.1, by simpa using this.2⟩
    · have hs0 : s = 0 := by omega
      subst hs0
      rw [show o + 3 + 2 * 0 = o + 3 by omega] at hleaf
      rw [show o + 4 + 2 * 0 = o + 4 by omega] at hclimb
      refine ⟨fun _ => by rw [hF0]; exact hleaf, fun h => absurd h (by omega), ?_⟩
      rw [hF0, hgs]
      exact hclimb
  · refine tri_bind E (SpTri.tri_growsK E (SpGrows.neqWords_grows ..) _ _) fun b1 => ?_
    have hall : SpTri.AllIn ((climbId, BitVec.ofNat 64 (o + 4 + 2 * i)) :: (leafId, BitVec.ofNat 64 (o + 3 + 2 * i)) ::
        ([(hw.getD 0 z, hv E.heap ar i 0), (hw.getD 1 z, hv E.heap ar i 1), (hw.getD 2 z, hv E.heap ar i 2),
        (hw.getD 3 z, hv E.heap ar i 3), (hw.getD 4 z, hv E.heap ar i 4), (hw.getD 5 z, hv E.heap ar i 5),
        (hw.getD 6 z, hv E.heap ar i 6), (hw.getD 7 z, hv E.heap ar i 7)] ++
        [(one, 1#64), (z, 0#64), (qOn, 1#64), (kk, kkv), (pFC, pFCv), (kPrev, Ks (i - 1)),
          (pPrev', if i ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (i - 1) 6),
          (pFprev, if i = 0 then 0#64 else hv E.heap ar (i - 1) 7)]))
        [z, z, pPrev', pFprev, hw.getD 6 z, hw.getD 4 z, hw.getD 5 z, hw.getD 1 z,
          if i + 1 = sts.length then pFC else hw.getD 7 z]
        [0#64, 0#64, if i ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (i - 1) 6,
          if i = 0 then 0#64 else hv E.heap ar (i - 1) 7, hv E.heap ar i 6, hv E.heap ar i 4, hv E.heap ar i 5,
          hv E.heap ar i 1, if i + 1 = sts.length then pFCv else hv E.heap ar i 7] := by
      by_cases hl : i + 1 = sts.length <;> simp [SpTri.AllIn, hl]
    refine tri_bind E (tri_conseq E (tri_calledR E (fun n _ => Known E _ n ∧ _) (SpTri.known_mono E _ _) qOn leafId z kPrev _)
      (fun n e h => ⟨h, (h.1 (qOn, 1#64) (by simp)).1, (h.1 (leafId, BitVec.ofNat 64 (o + 3 + 2 * i)) (by simp)).1,
        (h.1 (z, 0#64) (by simp)).1, (h.1 (kPrev, Ks (i - 1)) (by simp)).1,
        SpTri.allIn_lt E _ n h.1 _ _ hall, by rw [(h.1 (qOn, 1#64) (by simp)).2]; exact hbq⟩)
      fun kS n e ⟨hkS, ⟨hK, hF⟩, hc⟩ => (show Known E ((kS, E.w kS) :: _) n ∧ (_ ∧ CalledR E (BitVec.ofNat 64 (o + 3 + 2 * i))
        0#64 (Ks (i - 1)) [0#64, 0#64, if i ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (i - 1) 6,
          if i = 0 then 0#64 else hv E.heap ar (i - 1) 7, hv E.heap ar i 6, hv E.heap ar i 4, hv E.heap ar i 5,
          hv E.heap ar i 1, if i + 1 = sts.length then pFCv else hv E.heap ar i 7] (E.w kS)) from
        ⟨fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hkS, rfl⟩
          · exact hK p hp, hF, by
          rw [(hK (leafId, BitVec.ofNat 64 (o + 3 + 2 * i)) (by simp)).2, (hK (z, 0#64) (by simp)).2,
            (hK (kPrev, Ks (i - 1)) (by simp)).2,
            SpTri.allIn_map E _ n hK _ _ hall] at hc
          exact hc⟩)) fun kS => ?_
    refine tri_bind E (SpTri.tri_constK E _ _ _) fun half0 => ?_
    refine tri_bind E (SpTri.tri_calledK E _ _ qOn climbId z kS [z, hw.getD 5 z, hw.getD 3 z, hw.getD 2 z, one, half0]
      1#64 (BitVec.ofNat 64 (o + 4 + 2 * i)) 0#64 (E.w kS)
      [0#64, hv E.heap ar i 5, hv E.heap ar i 3, hv E.heap ar i 2, 1#64, BitVec.ofNat 64 (2 ^ (sts[i].h - 1))]
      (by simp) hbq (by simp) (by simp) (by simp) (by simp [SpTri.AllIn])) fun _ => ?_
    refine tri_ite E _ (fun _ => ?_) fun h => absurd (Nat.pos_of_ne_zero h0) h
    let Ks' : Nat → BitVec 64 := fun j => if j = i then E.w kS else Ks j
    refine tri_ret E _ fun n e ⟨hK, ⟨⟨⟨hF0, hFs⟩, hleaf⟩, hclimb⟩⟩ => ⟨_, rfl, Ks', fun p hp => ?_, ?_, fun s hs => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hK (one, 1#64) (by simp)
      · exact hK (z, 0#64) (by simp)
      · exact hK (qOn, 1#64) (by simp)
      · exact hK (kk, kkv) (by simp)
      · exact hK (pFC, pFCv) (by simp [pFCv])
      · refine ⟨(hK (kS, E.w kS) (by simp)).1, ?_⟩
        show E.w kS = Ks' (i + 1 - 1)
        simp [Ks']
      · refine ⟨(hK (hw.getD 6 z, hv E.heap ar i 6) (by simp)).1, ?_⟩
        rw [ite_eq_right (by omega), show i + 1 - 1 = i by omega]
        exact (hK (hw.getD 6 z, hv E.heap ar i 6) (by simp)).2
      · refine ⟨(hK (hw.getD 7 z, hv E.heap ar i 7) (by simp)).1, ?_⟩
        rw [ite_eq_right (by omega), show i + 1 - 1 = i by omega]
        exact (hK (hw.getD 7 z, hv E.heap ar i 7) (by simp)).2
    · simp only [Ks', ite_eq_right (Ne.symm h0)]; exact hF0
    · by_cases hsi : s < i
      · exact stageCall_congr _ _ _ _ _ _ _ Ks Ks' s (fun j hj => by simp only [Ks']; rw [ite_eq_right (by omega)]) (hFs s hsi)
      · have hs' : s = i := by omega
        subst hs'
        refine ⟨fun h => absurd h h0, fun _ => ?_, ?_⟩
        · have e1 : Ks' (s - 1) = Ks (s - 1) := by simp only [Ks']; rw [ite_eq_right (by omega)]
          have e2 : Ks' s = E.w kS := by simp [Ks']
          have e3 : (if s ≤ 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (s - 1) 6) =
              (if s = 1 then BitVec.ofNat 64 ar.sCell else hv E.heap ar (s - 1) 6) := by
            by_cases h1 : s = 1
            · simp [h1]
            · rw [ite_eq_right (by omega), ite_eq_right h1]
          rw [e1, e2, ← e3, show hv E.heap ar (s - 1) 7 = (if s = 0 then 0#64 else hv E.heap ar (s - 1) 7) from
            (ite_eq_right h0).symm]
          exact hleaf
        · have e2 : Ks' s = E.w kS := by simp [Ks']
          rw [e2, hgs]
          exact hclimb

theorem StageCall.mono (heap : BitVec 64 → BitVec 64 × BitVec 64)
    {C C' : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → Prop}
    {CR CR' : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64) → BitVec 64 → Prop}
    (hC : ∀ k a0 a1 cs, C k a0 a1 cs → C' k a0 a1 cs) (hCR : ∀ k a0 a1 cs ret, CR k a0 a1 cs ret → CR' k a0 a1 cs ret)
    {ar : TxArena} {sts : List SemVmQueryPhase.QpStage} {o : Nat} {pFC : BitVec 64} {Ks : Nat → BitVec 64} {s : Nat}
    (h : StageCall heap C CR ar sts o pFC Ks s) : StageCall heap C' CR' ar sts o pFC Ks s :=
  ⟨fun h0 => hC _ _ _ _ (h.1 h0), fun h0 => hCR _ _ _ _ _ (h.2.1 h0), hC _ _ _ _ h.2.2⟩

/-- **The stages' records, from the derivation.** For the book the emitter writes, in an accepted
run over the real sponge, the opening's entry makes every stage's calls (`StageCall`) from the
count at `kCell`, the codeword table at the second word of the cell after the stage headers, and
each call's record derives with status `0` (a later stage's leaf chain returning the count its
climb chain and the next stage run on). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem opening_stages (steps : List (Step Dsig.BinField.bin320)) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r) (SemVmTranscript.digestWords r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∃ Ks : Nat → BitVec 64, Ks 0 = (heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1 ∧
      ∀ s < r.folds.length, StageCall heap
        (fun k a0 a1 cs => ∃ f ret fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (fun k a0 a1 cs ret => ∃ f fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F) ⟨k, a0, a1, f, ret, fuel, 0#64, cs⟩)
        (openingPlan r).arena (SemVmQueryPhase.qpStages r (openingPlan r)) (4 + nRegions steps)
        (heap (BitVec.ofNat 64 (SemVmQueryPhase.qpHdr (openingPlan r).arena + 4 * r.folds.length))).2 Ks s := by
  obtain ⟨-, -, -, -, hnq, -, -, -, hsC⟩ :=
    queryChecked_facts _ _ (opening_queryChecked steps calls op r desc rootPos claimOff hop hchk)
  obtain ⟨hentry, re, hent, hre, hres⟩ := opening_entry steps calls op r desc rootPos claimOff hop hchk heap r0 hder
    hreg hsel hstatus
  obtain ⟨E, hE, -, -, hcalls, htri⟩ := entry_tri_head _ heap _ _ _ _ _ _ _ hentry re hent hre hres
  obtain ⟨_, _, _, ⟨Ks, hK0, hKs⟩, -, -⟩ := htri _ (tri_txEntryTail_q E _ _ (by omega) (by omega) _ _ _ _ _ _ _
    fun k => qpEntryMerged_stages E _ _ _ _ _ _ _ _ k _ (E.heap (BitVec.ofNat 64 (openingPlan r).arena.kCell)).1)
  rw [hE] at hK0 hKs
  refine ⟨Ks, hK0, fun s hs => ?_⟩
  have h := hKs s (by rw [TransparentOpeningEntry.qpStages_length]; exact hs)
  rw [TransparentOpeningEntry.qpStages_length] at h
  refine StageCall.mono heap (fun k a0 a1 cs ⟨f, rep, hmem, hst⟩ => ⟨f, rep.getD 0 0#64, rep.getD 1 0#64, ?_⟩)
    (fun k a0 a1 cs ret ⟨f, rep, hmem, hst, hret⟩ => ⟨f, rep.getD 1 0#64, ?_⟩) h
  · have h := hcalls _ _ _ _ _ _ hmem; rw [hst] at h; exact h
  · have h := hcalls _ _ _ _ _ _ hmem; rw [hst, hret] at h; exact h

#assert_std_axioms tri_calledR stageCall_congr tri_ex loopInv_mono known_hdr qpEntryMerged_stages StageCall.mono
  opening_stages

end PanZk.Zkvm.TransparentOpeningQuery
