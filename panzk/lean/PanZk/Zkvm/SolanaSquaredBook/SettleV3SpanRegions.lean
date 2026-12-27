-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanProgram
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lanes
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Tree
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lifts
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Kernel
import PanZk.Zkvm.SolanaSquaredBook.Signed
import PanZk.Zkvm.SolanaSquaredFoldSound

/-!
# The non-entry regions of the custody span book meet their contracts

Regions `0..8` are `TransparentMachine.machineBook` (checked via `Fold.called_proof` on `BookSem`),
and region `9` is the entry `spanSettleSrc`. Here we prove every helper region `10..18` meets its
contract in `spanContracts`:

* `10`: `spanChainSrc` (`Fold.Chained`)
* `11`: `spanRecordSrc` (`spanRecordC`, including native `kind = 1` forced calls and refund count)
* `12`: `spanOutSrc` (`outC`)
* `13`: `spanNodeSrc` (`nodeC`)
* `14`: `spanLeafSrc` (`leafC`)
* `15`: `spanMemberSrc` (`spanMemberC`)
* `16`: `spanClimbSrc` (`Climbs`)
* `17`: `spanSigSrc` (`SigLeft`)
* `18`: `spanReturnedSrc` (`spanReturnedC`, refund scan over the exit tape)
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## Unified record crossing & refund-scan semantics -/

/-- The crossing that an inbox record enters the ledger as, including native forced public calls (`kind = 1`). -/
def spanCrossing (H : Comp) (r : Record) : Crossing :=
  if r.mint = Dg.zero then
    if r.kind = 1#64 then ⟨r.recipient, r.amount, kCall, carried H r.refund r.payload⟩
    else ⟨r.recipient, r.amount, kValue, carried H r.refund Dg.zero⟩
  else ⟨r.recipient, r.amount, tokenKind r.decimals, carried H r.refund r.mint⟩

def SpanEntersAs (H : Comp) (r : Record) (x : Crossing) : Prop := spanCrossing H r = x

/-- The block of `carried` that a record's crossing is made of was compressed. -/
def Record.SpanCarried (Q : Asked) (r : Record) : Prop :=
  Q r.refund (if r.mint = Dg.zero then (if r.kind = 1#64 then r.payload else Dg.zero) else r.mint)

/-- The records `rs` are numbered consecutively from `i`, none was posted after `ref`, and they enter as `ds`. -/
inductive SpanTaken (H : Comp) (ref : Word) : Word → List Record → List Crossing → Prop where
  | nil (i : Word) : SpanTaken H ref i [] []
  | cons {i : Word} {r : Record} {x : Crossing} {rs : List Record} {ds : List Crossing}
      (seq : r.seq = i) (old : r.posted.toNat ≤ ref.toNat)
      (enters : SpanEntersAs H r x) (rest : SpanTaken H ref (i + 1#64) rs ds) :
      SpanTaken H ref i (r :: rs) (x :: ds)

theorem SpanTaken.length {H : Comp} {ref i : Word} {rs : List Record} {ds : List Crossing}
    (h : SpanTaken H ref i rs ds) : rs.length = ds.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.length_cons, ih]

/-- Number of forced calls in `xs` (starting at inbox index `i`) that were NOT refunded in `es`. -/
def spanCalls (es : List Crossing) : Word → List Crossing → Nat
  | _, [] => 0
  | i, x :: xs => (if x.kind = kCall ∧ wentBack es i = false then 1 else 0) + spanCalls es (i + 1#64) xs

theorem spanCalls_le (es : List Crossing) (i : Word) (xs : List Crossing) :
    spanCalls es i xs ≤ xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [spanCalls, List.length_cons]
    have h := ih (i + 1#64)
    split <;> omega

theorem owes_eq_len_add_spanCalls (es : List Crossing) (i : Word) (xs : List Crossing) :
    owes es i xs = xs.length + spanCalls es i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [owes, spanCalls, List.length_cons, ih]
    split <;> omega

theorem tokenKind_ne_kCall (d : Word) : tokenKind d ≠ kCall := by
  intro h
  have hlow := congrArg (fun w => w &&& 0xff#64) h
  rw [tokenKind_low] at hlow
  exact absurd hlow (by decide)

theorem spanCrossing_kind_kCall (H : Comp) (r : Record) :
    (spanCrossing H r).kind = kCall ↔ r.mint = Dg.zero ∧ r.kind = 1#64 := by
  unfold spanCrossing
  by_cases hm : r.mint = Dg.zero
  · rw [ite_eq_left hm]
    by_cases hk : r.kind = 1#64
    · rw [ite_eq_left hk]; exact ⟨fun _ => ⟨hm, hk⟩, fun _ => rfl⟩
    · rw [ite_eq_right hk]
      exact ⟨fun h => absurd h (by simp [kValue, kCall]), fun ⟨_, h⟩ => absurd h hk⟩
  · rw [ite_eq_right hm]
    exact ⟨fun h => absurd h (tokenKind_ne_kCall r.decimals), fun ⟨h, _⟩ => absurd h hm⟩

/-- The exit tape read from `mem 9 -> names`, `(names+10).2`, `(names+12).1` by BOTH `spanRecordProg` and `spanSettleProg`. -/
def spanTapeExits (mem : Heap) : List Crossing :=
  let names := (mem 9#64).2
  crossingsAt mem (mem (names + 10#64)).2.toNat (mem (names + 12#64)).1

/-- The kernel queue entry corresponding to an inbox record (native deposit, native forced public call, or bridged token). -/
def spanDepositOf (H : Comp) (r : Record) : Deposit :=
  if r.mint = Dg.zero then
    if r.kind = 1#64 then ⟨native, r.amount.toNat, wide r.recipient, some (wide r.payload), none, none⟩
    else ⟨native, r.amount.toNat, wide r.recipient, none, none, none⟩
  else
    ⟨mintAsset H (tokenKind r.decimals) r.mint, r.amount.toNat, wide r.recipient, none, none,
      some (bridgeReg (bridgeOf H r.mint (tokenKind r.decimals)))⟩

theorem spanDepositOf_of_no_call (H : Comp) (r : Record) (h : ¬(r.mint = Dg.zero ∧ r.kind = 1#64)) :
    spanDepositOf H r = depositOf H r := by
  unfold spanDepositOf depositOf
  by_cases hm : r.mint = Dg.zero
  · have hk : r.kind ≠ 1#64 := fun hk => h ⟨hm, hk⟩
    simp [hm, hk]
  · simp [hm]

theorem SpanEntersAs.entryIs {r : Record} {x : Crossing} (h : SpanEntersAs H r x) (c : r.SpanCarried Q) :
    EntryIs H Q (spanDepositOf H r) x := by
  rw [← h]
  unfold spanCrossing spanDepositOf
  unfold Record.SpanCarried at c
  by_cases hm : r.mint = Dg.zero
  · simp only [hm, ite_true] at c ⊢
    by_cases hk : r.kind = 1#64
    · simp only [hk, ite_true] at c ⊢
      exact .inr (.inl ⟨rfl, r.refund, r.payload, c, rfl, rfl⟩)
    · simp only [hk, ite_false] at c ⊢
      exact .inl ⟨rfl, rfl⟩
  · simp only [hm, ite_false] at c ⊢
    exact .inr (.inr (.inr ⟨tokenKind_low _, r.refund, r.mint, c, rfl, rfl⟩))

theorem SpanTaken.next {cfg : Config} {ref i0 : Word} {rs : List Record} {ds : List Crossing}
    (t : SpanTaken H ref i0 rs ds) (start : Nat) (c : ∀ r ∈ rs, r.SpanCarried Q)
    (q : ∀ j (hj : j < rs.length), cfg.deposits[start + j]? = some (spanDepositOf H rs[j])) :
    NextDeposits H Q cfg start ds := by
  induction t generalizing start with
  | nil =>
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  | @cons i r x rs ds _ _ enters rest ih =>
    intro j hj
    cases j with
    | zero =>
      refine ⟨spanDepositOf H r, ?_, enters.entryIs (c r List.mem_cons_self)⟩
      simpa using q 0 (Nat.zero_lt_succ _)
    | succ j =>
      have hrec := ih (start + 1) (fun a m => c a (List.mem_cons_of_mem _ m)) (fun k hk => by
        rw [Nat.add_assoc, Nat.add_comm 1 k]
        exact q (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at hrec

theorem SpanTaken.taken_of_no_calls {ref i : Word} {rs : List Record} {ds : List Crossing}
    (t : SpanTaken H ref i rs ds) (noCall : ∀ r ∈ rs, ¬(r.mint = Dg.zero ∧ r.kind = 1#64)) :
    Taken H ref i rs ds ∧ (∀ es, spanCalls es i ds = 0) := by
  induction t with
  | nil => exact ⟨.nil _, fun _ => rfl⟩
  | @cons i r x rs ds hseq hold enters rest ih =>
    have hnc := noCall r List.mem_cons_self
    obtain ⟨t', hc'⟩ := ih (fun a m => noCall a (List.mem_cons_of_mem _ m))
    have hx : EntersAs H r x := by
      rw [← enters]; unfold spanCrossing
      by_cases hm : r.mint = Dg.zero
      · have hk : r.kind ≠ 1#64 := fun hk => hnc ⟨hm, hk⟩
        simp only [hm, ite_true, hk, ite_false]
        exact .lamports r hm
      · simp only [hm, ite_false]
        exact .tokens r hm
    have hnk : x.kind ≠ kCall := fun h => hnc ((spanCrossing_kind_kCall H r).1 (enters ▸ h))
    refine ⟨.cons hseq hold hx t', fun es => ?_⟩
    simp only [spanCalls, hnk, false_and, ite_false, Nat.zero_add, hc' es]

/-! ## Contracts -/

/-- `18`: refund scan over the exit tape. Returns `1` iff an exit carries `kBack` and `⟨seq, 0, 0, 0⟩`. -/
def spanReturnedC : RegionContract := fun mem p n cs ret =>
  cs.length = 1 ∧ ret = if wentBack (crossingsAt mem n.toNat p) (cs.getD 0 0#64) then 1#64 else 0#64

/-- `11`: unified inbox record lane (native deposits, native `kind = 1` forced calls with refund scan, and tokens). -/
def spanRecordC (H : Comp) (Q : Asked) : RegionContract := fun mem p n cs ret =>
  cs.length = 16 ∧ (n ≠ 0#64 →
    ∃ ds : List Crossing,
      SpanTaken H (cs.getD 13 0#64) (cs.getD 12 0#64) (recordsAt mem n.toNat p) ds ∧
      (∀ r ∈ recordsAt mem n.toNat p, r.SpanCarried Q) ∧
      ChainIn H Q (dgAt cs 0) (inBlocks ds) ∧ chainFrom H (dgAt cs 0) (inBlocks ds) = dgAt cs 4 ∧
      (List.range 5).map (spineWord mem ret) =
        (linked keccakF24 (dgAt cs 8) (recordsAt mem n.toNat p)).words ++
          [cs.getD 14 0#64 + w64 (spanCalls (spanTapeExits mem) (cs.getD 12 0#64) ds)])

/-- `15`: committee member quorum lane (without claim-chain carry). -/
def spanMemberC (H : Comp) (Q : Asked) : RegionContract := fun _ _ n cs _ =>
  cs.length = 14 ∧ (n ≠ 0#64 →
    ∃ ks : List Dg, ks.length = n.toNat ∧ ChainIn H Q (dgAt cs 0) ks ∧ chainFrom H (dgAt cs 0) ks = dgAt cs 8 ∧
      Members H Q (cs.getD 12 0#64).toNat (dgAt cs 4) ks (cs.getD 13 0#64).toNat)

/-- Contracts of `custodySpanBook fixed` for helper regions `10..18`; regions `0..9` have trivial contracts
here so `BookSem` on `0..8` lifts directly through `Fold.called_proof`. -/
def spanContracts (fixed : Dg) (H : Comp) (Q : Asked) : BookContracts (custodySpanBook fixed) := fun k =>
  if k = rSpanChain then Fold.Chained H Q
  else if k = rSpanRecord then spanRecordC H Q
  else if k = rSpanOut then outC H Q
  else if k = rSpanNode then nodeC
  else if k = rSpanLeaf then leafC
  else if k = rSpanMember then spanMemberC H Q
  else if k = rSpanClimb then fun mem _ a1 cs ret =>
    Climbs H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (mem ret).1) (recAt mem (mem ret).2)
  else if k = rSpanSig then fun mem _ a1 cs ret =>
    SigLeft H Q a1.toNat (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (recAt mem ret)
  else if k = rSpanReturned then spanReturnedC
  else fun _ _ _ _ _ => True

theorem spanC_chain (fixed : Dg) : spanContracts fixed H Q rSpanChain = Fold.Chained H Q := rfl
theorem spanC_record (fixed : Dg) : spanContracts fixed H Q rSpanRecord = spanRecordC H Q := rfl
theorem spanC_out (fixed : Dg) : spanContracts fixed H Q rSpanOut = outC H Q := rfl
theorem spanC_node (fixed : Dg) : spanContracts fixed H Q rSpanNode = nodeC := rfl
theorem spanC_leaf (fixed : Dg) : spanContracts fixed H Q rSpanLeaf = leafC := rfl
theorem spanC_member (fixed : Dg) : spanContracts fixed H Q rSpanMember = spanMemberC H Q := rfl
theorem spanC_climb (fixed : Dg) :
    spanContracts fixed H Q rSpanClimb = fun mem _ a1 cs ret =>
      Climbs H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (mem ret).1) (recAt mem (mem ret).2) := rfl
theorem spanC_sig (fixed : Dg) :
    spanContracts fixed H Q rSpanSig = fun mem _ a1 cs ret =>
      SigLeft H Q a1.toNat (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (recAt mem ret) := rfl
theorem spanC_returned (fixed : Dg) : spanContracts fixed H Q rSpanReturned = spanReturnedC := rfl

/-! ## Region 10 (`spanChainSrc`) -/

set_option maxHeartbeats 2000000 in
theorem spanChain_region (fixed : Dg) (hs : IsComp H Q sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanChainSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hg : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  rw [spanC_chain]
  show SemBWP mem sponge _ V _ true _ es₁ (Fold.chainProg rSpanChain) (fun r _ _ => Fold.Chained H Q mem a0 a1 cs (V r.id))
  unfold Fold.chainProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  bstep one h5
  bstep kk h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with b h8
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro a' _ _ _ ⟨_, ha', h9⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro g' _ _ _ ⟨_, hg', h10⟩
  have ⟨_, _, _, _⟩ := ha'
  have ⟨_, _, _, _⟩ := hg'
  bstep p' h11
  bstep n' h12
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h13, _⟩
  bstep last h14
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bfrag allocD_bwp (by dlt) with x h15
  bfrag allocD_bwp (by dlt) with y h16
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h17, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h18⟩
  have h1' : V p.id = a0 := h1.2.trans e0
  have h2' : V n.id = a1 := h2.trans e1
  rw [h2'] at h7 h12
  rw [h7, maskOf_getLsbD_zero] at h18
  rw [h18]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h14, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h17 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e₁ : recAt mem (mem (V e.id)).1 = DW.v V (dwAt 2) := by rw [c]; exact h15 t
    have e₂ : recAt mem (mem (V e.id)).2 = DW.v V (dwAt 6) := by rw [c]; exact h16 t
    exact ⟨by rw [e₁, ha]; rfl, by rw [e₂, hg]; rfl, trivial, trivial⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h13 t rfl
    dsimp only at c
    rw [h6, show (BitVec.ofNat 64 rSpanChain).toNat = rSpanChain from rfl, spanC_chain] at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    obtain ⟨qa, Qa⟩ := h9 t
    obtain ⟨qg, Qg⟩ := h10 t
    have hb : b.v V = recAt mem a0 := by rw [h8 t, h1']
    have hp' : V p'.id = a0 + 2#64 := by rw [h11, h1']
    have hn' : (V n'.id).toNat = j := by rw [h12, h5]; exact hj'
    rw [hb, ha] at qa Qa
    rw [hb, hg] at qg Qg
    change recAt mem (mem (V next.id)).1 = chainFrom H (a'.v V) (Fold.blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      recAt mem (mem (V next.id)).2 = chainFrom H (g'.v V) (Fold.blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      ChainIn H Q (a'.v V) (Fold.blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      ChainIn H Q (g'.v V) (Fold.blocksAt mem (V p'.id) (V n'.id).toNat) at c
    rw [hp', hn', qa, qg] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    show recAt mem (mem (V next.id)).1 = chainFrom H (dgAt cs 0) (Fold.blocksAt mem a0 a1.toNat) ∧
      recAt mem (mem (V next.id)).2 = chainFrom H (dgAt cs 4) (Fold.blocksAt mem a0 a1.toNat) ∧
      ChainIn H Q (dgAt cs 0) (Fold.blocksAt mem a0 a1.toNat) ∧ ChainIn H Q (dgAt cs 4) (Fold.blocksAt mem a0 a1.toNat)
    rw [hj]
    exact ⟨c1, c2, ⟨Qa, c3⟩, ⟨Qg, c4⟩⟩

/-! ## Regions 16 & 17 (`spanClimbSrc`, `spanSigSrc`) -/

set_option maxHeartbeats 2000000 in
theorem spanClimb_region (fixed : Dg) (hs : IsComp H Q sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanClimbSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 hvc
  have hi : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hv : DW.v V (dwAt 3) = dgAt cs 1 := Dg.ext (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide))
  have hw : DW.v V (dwAt 7) = dgAt cs 5 := Dg.ext (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide)) (hvc 8 (by decide))
  clear hvc
  rw [spanC_climb]
  show SemBWP mem sponge _ V _ true _ es₁ spanClimbProg (fun r _ _ => Climbs H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5)
    (recAt mem (mem (V r.id)).1) (recAt mem (mem (V r.id)).2))
  rw [← hi, ← hv, ← hw]
  unfold spanClimbProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  bstep zero h4
  bstep one h5
  bstep self hself
  bstep more h6
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with s h7
  bstep odd h8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r h10
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro v' _ _ _ ⟨_, hv', h11⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with l' h12
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r' h13
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro w' _ _ _ ⟨_, hw', h14⟩
  have ⟨_, _, _, _⟩ := hv'
  have ⟨_, _, _, _⟩ := hw'
  bstep idx' h15
  bstep p' h16
  bstep n' h17
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h18, _⟩
  bstep last h19
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h20⟩
  bfrag allocD_bwp (by dlt) with x h21
  bfrag allocD_bwp (by dlt) with y h22
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h23, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h24⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 2 := by assumption
  rw [h2] at h6 h17
  rw [h3] at h8 h15 h20
  rw [h6, maskOf_getLsbD_zero] at h24
  rw [h24]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h19, h6, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h23 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e₁ : recAt mem (mem (V e.id)).1 = DW.v V (dwAt 3) := by rw [c]; exact h21 t
    have e₂ : recAt mem (mem (V e.id)).2 = DW.v V (dwAt 7) := by rw [c]; exact h22 t
    refine ⟨[], rfl, ⟨?_, e₁.symm⟩, ⟨?_, e₂.symm⟩⟩ <;> (rw [h20 t, h4]; rfl)
  · have on : (V more.id).getLsbD 0 = true := by rw [h6, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h18 t rfl
    dsimp only at c
    rw [hself, show (BitVec.ofNat 64 rSpanClimb).toNat = rSpanClimb from rfl, spanC_climb] at c
    change Climbs H Q (V idx'.id).toNat (V n'.id).toNat (v'.v V) (w'.v V) _ _ at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    rw [h17, h5, hj', h15] at c
    rw [show (V 2 >>> (1 : UInt8).toNat).toNat = (V 2).toNat / 2 from half _] at c
    obtain ⟨sibs, hl, p₁, p₂⟩ := c
    obtain ⟨a₁, q₁⟩ := h11 t
    obtain ⟨a₂, q₂⟩ := h14 t
    rw [h9, h10, h8, maskOf_getLsbD_zero, odd_bit] at a₁ q₁
    rw [h12, h13, h8, maskOf_getLsbD_zero, odd_bit] at a₂ q₂
    refine ⟨s.v V :: sibs, by rw [List.length_cons, hl, hj], ?_, ?_⟩
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₁ q₁ ⊢
        exact ⟨q₁, by rw [← a₁]; exact p₁⟩
    · unfold Path
      by_cases m : (V 2).toNat % 2 = 1
      · simp only [m, decide_true, ite_true] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩
      · simp only [m, decide_false, Bool.false_eq_true, ite_false] at a₂ q₂ ⊢
        exact ⟨q₂, by rw [← a₂]; exact p₂⟩

set_option maxHeartbeats 2000000 in
theorem spanSig_region (fixed : Dg) (hs : IsComp H Q sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanSigSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V es₁ e0 e1 hvc
  have hm : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsum : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc
  rw [spanC_sig]
  show SemBWP mem sponge _ V _ true _ es₁ spanSigProg (fun r _ _ =>
    SigLeft H Q a1.toNat (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (recAt mem (V r.id)))
  rw [← hm, ← ha, ← hsum]
  unfold spanSigProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro sum _ _ _ ⟨_, _, _, _, h3⟩
  (try dsimp only)
  bstep zero h4
  bstep one h5
  bstep self h6
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₀ _ _ _ ⟨_, hl₀, _, s₀, k₀⟩
  have ⟨_, _, _, _⟩ := hl₀
  bstep p₁ h8
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₁ _ _ _ ⟨_, hl₁, _, s₁, k₁⟩
  have ⟨_, _, _, _⟩ := hl₁
  bstep p₂ h9
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₂ _ _ _ ⟨_, hl₂, _, s₂, k₂⟩
  have ⟨_, _, _, _⟩ := hl₂
  bstep p₃ h10
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₃ _ _ _ ⟨_, hl₃, _, s₃, k₃⟩
  have ⟨_, _, _, _⟩ := hl₃
  bstep b0 h17
  bstep b1 h18
  bstep ma h19
  bstep b2 h20
  bstep b3 h21
  bstep mb h22
  bstep b4 h23
  bstep b5 h24
  bstep mc h25
  bstep md h26
  bstep p' h27
  bstep n' h28
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (sig_carry (m := ⟨ma, mb, mc, md⟩) (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by wlt))).weaken ?_
  intro next _ _ _ ⟨_, _, h29, _⟩
  bstep last h30
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep t h31
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h32⟩
  refine (allocD_bwp (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h33⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h34⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V sum.id = V 10 := by assumption
  rw [h2, h5] at h28
  rw [h7, maskOf_getLsbD_zero] at h34
  rw [h34]
  intro nz
  have z : a1 ≠ 0#64 := fun e => nz (by rw [e]; rfl)
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [← h28] at hj'
  have rest : ∃ xs : List Dg, xs.length = 4 * j ∧ EndsIn H Q xs ((DW.v V (dwAt 2)).nat / 256) ∧
      ChainIn H Q (l₃.1.v V) (ends H xs ((DW.v V (dwAt 2)).nat / 256)) ∧
      chainFrom H (l₃.1.v V) (ends H xs ((DW.v V (dwAt 2)).nat / 256)) =
        recAt mem (if decide (V n'.id ≠ 0#64) = true then V next.id else V e.id) ∧
      V l₃.2.id + w64 (digitSum (4 * j) ((DW.v V (dwAt 2)).nat / 256)) = w64 sigSum := by
    by_cases z' : V n'.id = 0#64
    · have on : (V last.id).getLsbD 0 = true := by rw [h30, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      simp only [z', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨[], rfl, trivial, trivial, (h33 tt).symm, ?_⟩
      rw [h32 tt, h31]
      show BitVec.ofNat 64 sigSum + w64 0 = w64 sigSum
      exact BitVec.add_zero _
    · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      simp only [ne_eq, z', not_false_eq_true, decide_true, ite_true]
      have c := h29 tt rfl
      dsimp only at c
      rw [h6, show (BitVec.ofNat 64 rSpanSig).toNat = rSpanSig from rfl, spanC_sig] at c
      change SigLeft H Q (V n'.id).toNat ⟨V ma.id, V mb.id, V mc.id, V md.id⟩ (l₃.1.v V) (V l₃.2.id) _ at c
      rw [hj', h19, h22, h25, h17, h18, h20, h21, h23, h24, h26] at c
      change SigLeft H Q j (shr8 (DW.v V (dwAt 2))) (l₃.1.v V) (V l₃.2.id) _ at c
      have c := c (fun e => z' (BitVec.eq_of_toNat_eq (by rw [hj', e]; rfl)))
      rw [shr8_nat] at c
      exact c
  obtain ⟨xs, hl, hin, hch, hk, hs'⟩ := rest
  have t₀ : (V (dwAt 2).a.id >>> (0 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat % 4 := digit0 (DW.v V (dwAt 2))
  have t₁ : (V (dwAt 2).a.id >>> (2 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 4 % 4 := digit1 (DW.v V (dwAt 2))
  have t₂ : (V (dwAt 2).a.id >>> (4 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 16 % 4 := digit2 (DW.v V (dwAt 2))
  have t₃ : (V (dwAt 2).a.id >>> (6 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 64 % 4 := digit3 (DW.v V (dwAt 2))
  rw [word_of_digit t₀] at s₀
  rw [word_of_digit t₁] at s₁
  rw [word_of_digit t₂] at s₂
  rw [word_of_digit t₃] at s₃
  have k₀ := k₀ rfl
  have k₁ := k₁ rfl
  have k₂ := k₂ rfl
  have k₃ := k₃ rfl
  rw [t₀] at k₀
  rw [t₁] at k₁
  rw [t₂] at k₂
  rw [t₃] at k₃
  obtain ⟨w₀, q₀, e₀⟩ := k₀
  obtain ⟨w₁, q₁, e₁⟩ := k₁
  obtain ⟨w₂, q₂, e₂⟩ := k₂
  obtain ⟨w₃, q₃, e₃⟩ := k₃
  rw [e₀] at q₁ e₁
  rw [e₁] at q₂ e₂
  rw [e₂] at q₃ e₃
  rw [e₃] at hch hk
  refine ⟨recAt mem (V p.id) :: recAt mem (V p₁.id) :: recAt mem (V p₂.id) :: recAt mem (V p₃.id) :: xs, ?_,
    (endsIn_byte ..).2 ⟨w₀, w₁, w₂, w₃, hin⟩, ?_, ?_, ?_⟩
  · rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, hl, hj]; omega
  · rw [ends_byte]; exact ⟨q₀, q₁, q₂, q₃, hch⟩
  · rw [ends_byte]; exact hk
  · rw [hj, digitSum_byte, ← hs', s₃, s₂, s₁, s₀, h3]
    simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Fragments for signatures and members (`rSpanMember`, `rSpanClimb`, `rSpanSig`) -/

section
variable {fixed : Dg} {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem spanClimbM_bwp {sib idx : W .u64} {levels : Word} {v w : DW} (hs : sib.id < n) (hi : idx.id < n) (hv : v.Lt n) (hw : w.Lt n) :
    SemBWP mem sponge (ContractCallOk (spanContracts fixed H Q) mem) V g gVal n es (spanClimbM sib idx levels v w) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.Lt n') ∧
      (gVal = true → Climbs H Q (V idx.id).toNat levels.toNat (v.v V) (w.v V) (o.1.v V) (o.2.v V))) := by
  obtain ⟨_, _, _, _⟩ := hv
  obtain ⟨_, _, _, _⟩ := hw
  unfold spanClimbM
  bstep k h1
  bstep m h2
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro p _ _ _ ⟨_, _, h3, _⟩
  bstep r h4
  bfrag readD_bwp (by wlt) with x h5
  bfrag readD_bwp (by wlt) with y h6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, fun t => ?_⟩
  subst t
  have h3 := h3 rfl rfl
  have h4 := h4 rfl
  dsimp only at h3
  rw [h1, h2, show (BitVec.ofNat 64 rSpanClimb).toNat = rSpanClimb from rfl, spanC_climb] at h3
  dsimp only
  rw [h5 rfl, h6 rfl, h4.1, h4.2]
  exact h3

theorem spanSignedM_bwp (hs : IsComp H Q sponge) {l vk : DW} {nonce salt sig ksib zero : W .u64} {most : Nat}
    (hl : l.Lt n) (hv : vk.Lt n) (hi : nonce.id < n) (hsalt : salt.id < n) (hsig : sig.id < n) (hk : ksib.id < n) (hz : zero.id < n)
    (h0 : V zero.id = 0#64) (few : most < 2 ^ 64) :
    SemBWP mem sponge (ContractCallOk (spanContracts fixed H Q) mem) V g gVal n es (spanSignedM l vk nonce salt sig ksib zero most)
      (fun _ n' _ => n ≤ n' ∧
        (gVal = true → (V nonce.id).toNat % 2 ^ keyDepth < most ∧ ∃ s path, SigOk H Q (vk.v V) (V nonce.id).toNat (l.v V) s path)) := by
  have ⟨_, _, _, _⟩ := hl
  have ⟨_, _, _, _⟩ := hv
  unfold spanSignedM
  dsimp only
  bstep ks h2
  bstep lanes h33
  bstep low hlow
  bstep place hplace
  bstep top htop
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  bstep gen hgen
  bfrag hashD_bwp hs (by dlt) (by dlt) with msg hmsg
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (sig_carry (a := ⟨zero, gen, zero, zero⟩) (by dlt) (by dlt) (by wlt))) ?_
  intro o _ _ _ ⟨_, _, h34, _⟩
  bfrag readD_bwp (by wlt) with key hkey
  refine SemBWP.step (spanClimbM_bwp (fixed := fixed) (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, hclimb⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, fun t => ?_⟩
  subst t
  have at_ : (V place.id).toNat = (V nonce.id).toNat % 2 ^ keyDepth := by rw [hplace, hlow]; exact place_word _
  have less := hless rfl
  rw [at_, htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few] at less
  refine ⟨less, ?_⟩
  have h34 := h34 rfl rfl
  dsimp only at h34
  rw [h2, h33, show (BitVec.ofNat 64 rSpanSig).toNat = rSpanSig from rfl, spanC_sig] at h34
  have h34 : SigLeft H Q 32 (msg.v V) (DW.v V ⟨zero, gen, zero, zero⟩) (V zero.id) (recAt mem (V o.id)) := h34
  obtain ⟨xs, hn, hin, hch, open_, sum⟩ := h34 (by decide)
  obtain ⟨em, qm⟩ := hmsg rfl
  have salt_ : DW.v V ⟨salt, zero, zero, zero⟩ = saltOf (V salt.id) := by simp only [DW.v, h0]; rfl
  have start_ : DW.v V ⟨zero, gen, zero, zero⟩ = genOf (V nonce.id).toNat := by
    simp only [DW.v, h0, hgen, genOf]
    rw [← gen_word]; rfl
  rw [salt_] at em qm
  rw [em] at hin
  rw [start_, em] at hch open_
  rw [h0, em] at sum
  obtain ⟨path, hp, up, _⟩ := hclimb rfl
  rw [hsame rfl, hkey rfl, ← open_, at_] at up
  exact ⟨⟨V salt.id, xs⟩, path, hn, hp, qm, sum_of_word sum, hin, hch, up⟩

theorem span_member_carry {qacc m vk : DW} {idx need : W .u64} (h₁ : qacc.Lt n) (h₂ : m.Lt n) (h₃ : vk.Lt n) (h₄ : idx.id < n) (h₅ : need.id < n) :
    ∀ w ∈ qacc.wires ++ m.wires ++ vk.wires ++ [idx, need], w.id < n := by
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨_, _, _, _⟩ := h₁
  obtain ⟨_, _, _, _⟩ := h₂
  obtain ⟨_, _, _, _⟩ := h₃
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- `spanMembersM` under any guard, against `spanContracts`. -/
theorem spanMembersM_bwp (hs : IsComp H Q sponge) {q k t : W .u64} {vk m : DW} {idx : W .u64} {most : Nat} (few : most < 2 ^ 64)
    {zero : W .u64} (hq : q.id < n) (hk : k.id < n) (ht : t.id < n) (hv : vk.Lt n) (hm : m.Lt n) (hi : idx.id < n)
    (hz : zero.id < n) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk (spanContracts fixed H Q) mem) V g gVal n es (spanMembersM q k t vk m idx most zero)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → (V idx.id).toNat % 2 ^ keyDepth < most ∧ V t.id ≠ 0#64 ∧
        ∃ ks : List Dg, vk.v V = quorumKey H (V t.id) ks ∧ QuorumIn H Q (V t.id) ks ∧ Members H Q (V idx.id).toNat (m.v V) ks (V t.id).toNat)) := by
  cases gVal
  · exact sv3c_off
  unfold spanMembersM
  dsimp only
  bstep low hlow
  bstep place hplace
  bstep top htop
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  have less := hless rfl
  rw [hplace, hlow, place_word, htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few] at less
  bstep some_ h1
  bstep u h2
  bstep asks a1
  bstep u' a2
  bstep tag h3
  bstep last h3'
  bfrag readD_bwp (by wlt) with inner h4
  refine SemBWP.step (chainM_bwp hs _ (by dlt) fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro key _ _ _ ⟨_, _, hkey⟩
  have hkey := hkey rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  bstep r h5
  bstep q' h6
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (span_member_carry (qacc := ⟨tag, t, zero, zero⟩) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, h, _⟩
  refine ⟨by omega, fun _ => ⟨less, ne_of_mask a1 a2, ?_⟩⟩
  have h := h rfl rfl
  dsimp only at h
  rw [h5, show (BitVec.ofNat 64 rSpanMember).toNat = rSpanMember from rfl, spanC_member] at h
  have nz : V k.id ≠ 0#64 := ne_of_mask h1 h2
  obtain ⟨ks, _, hc, e, ms⟩ := h.2 nz
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, dgAt,
    List.getD_cons_zero, List.getD_cons_succ] at hc e ms
  have headv : (⟨V tag.id, V t.id, V zero.id, V zero.id⟩ : Dg) = quorumHead (V t.id) := by rw [h3, v0]; rfl
  have tailv : DW.v V ⟨last, zero, zero, zero⟩ = tailBlock := by simp only [DW.v, h3', v0]; rfl
  rw [headv] at hc e
  change chainFrom H (quorumHead (V t.id)) ks = DW.v V inner at e
  rw [List.map_replicate, tailv, ← e] at hkey
  refine ⟨ks, ?_, ChainIn.append.2 ⟨hc, hkey.2⟩, ms⟩
  rw [quorumKey, chainFrom_append, ← same]
  exact hkey.1

end

/-! ## Region 15 (`spanMemberSrc`) -/

set_option maxHeartbeats 3000000 in
theorem spanMember_region (fixed : Dg) (hs : IsComp H Q sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanMemberSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hq : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hm : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hk : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hidx : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  have hneed : V 15 = cs.getD 13 0#64 := hvc 13 (by decide)
  clear hvc
  rw [spanC_member]
  show SemBWP mem sponge _ V _ true _ es₁ spanMemberProg (fun _ _ _ => cs.length = 14 ∧ (a1 ≠ 0#64 →
    ∃ ks : List Dg, ks.length = a1.toNat ∧ ChainIn H Q (dgAt cs 0) ks ∧ chainFrom H (dgAt cs 0) ks = dgAt cs 8 ∧
      Members H Q (cs.getD 12 0#64).toNat (dgAt cs 4) ks (cs.getD 13 0#64).toNat))
  rw [← hq, ← hm, ← hk, ← hidx, ← hneed]
  unfold spanMemberProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro need _ _ _ ⟨_, _, _, _, h4⟩
  (try dsimp only)
  bstep zero h0
  bstep one h5
  bfrag readD_bwp (by wlt) with k i1
  bstep p₁ i2
  bstep x i3
  bstep p₂ i4
  bstep y i5
  bfrag hashD_bwp hs (by dlt) (by dlt) with qacc' w1
  bstep signs s1
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep owed s2
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, s3⟩
  refine (spanSignedM_bwp (fixed := fixed) hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)).weaken ?_
  intro _ _ _ _ ⟨_, s4⟩
  bstep less s5
  bstep need' s6
  bstep p' i6
  bstep n' i7
  bstep more m1
  bstep r r1
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (span_member_carry (by dlt) (by dlt) (by dlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, f1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f2⟩
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ _
  refine ⟨hcs, ?_⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 14 := by assumption
  have h4 : V need.id = V 15 := by assumption
  intro z
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [h2, h5] at i7
  rw [← i7] at hj'
  have tail : ∃ ks : List Dg, ks.length = j ∧ ChainIn H Q (qacc'.v V) ks ∧ chainFrom H (qacc'.v V) ks = DW.v V (dwAt 10) ∧
      Members H Q (V 14).toNat (DW.v V (dwAt 6)) ks (V need'.id).toNat := by
    by_cases z' : V n'.id = 0#64
    · have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      refine ⟨[], rfl, trivial, f2 tt, ?_⟩
      rw [f1 tt, h0]
      exact .none
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1, show (BitVec.ofNat 64 rSpanMember).toNat = rSpanMember from rfl, spanC_member] at c
      obtain ⟨ks, len, hc, e, ms⟩ := c.2 z'
      simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, dgAt,
        List.getD_cons_zero, List.getD_cons_succ] at hc e ms
      rw [h3] at ms
      exact ⟨ks, by rw [len, hj'], hc, e, ms⟩
  obtain ⟨ks, len, hc, e, ms⟩ := tail
  rw [w1.1] at hc e
  refine ⟨k.v V :: ks, by rw [List.length_cons, len, hj], ⟨w1.2, hc⟩, e, ?_⟩
  rw [← h4]
  by_cases sg : (V signs.id).getLsbD 0 = true
  · have tt : (true && (V signs.id).getLsbD 0) = true := by rw [sg]; rfl
    obtain ⟨c, hc1, hc2⟩ := step_down (ne_of_mask s2 (s3 tt))
    obtain ⟨_, s, path, ok⟩ := s4 tt
    rw [h3] at ok
    have en : V need'.id = V need.id - 1#64 := by rw [s6, ite_eq_left sg, s5, h5]
    rw [en, hc2] at ms
    rw [hc1]
    exact .signs _ _ _ s path ok ms
  · have en : V need'.id = V need.id := by rw [s6, ite_eq_right sg]
    rw [en] at ms
    exact .skips _ _ _ ms

/-! ## Region 18 (`spanReturnedSrc`) & Regions 11 & 12 (`spanRecordSrc`, `spanOutSrc`) -/

set_option maxHeartbeats 2000000 in
theorem spanReturned_region (fixed : Dg) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanReturnedSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hseq : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  clear hvc
  rw [spanC_returned]
  show SemBWP mem sponge _ V _ true _ es₁ spanReturnedProg (fun o _ _ =>
    cs.length = 1 ∧ V o.id = if wentBack (crossingsAt mem a1.toNat a0) (cs.getD 0 0#64) then 1#64 else 0#64)
  rw [← hseq]
  unfold spanReturnedProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  sv3a_carry seq h3
  bstep zero h0
  bstep one o1
  bstep back hb
  bstep self hself
  bstep more hm
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep q hq
  bfrag sv3a_readPair (by wlt) with data hdata
  bstep t ht
  sv3a_read amt_ tag htag
  bstep refund href
  bfrag eqD_bwp (by dlt) (by dlt) with ours hours
  bstep hit hhit
  bstep skip hskip
  bstep next hnext
  bstep left hleft
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro rest _ _ _ ⟨_, _, crest, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ans _ _ _ ⟨_, _, _, hans⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  refine ⟨hcs, ?_⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  have eseq : V seq.id = V 2 := h3
  rw [en] at hm hleft
  rw [hm, maskOf_getLsbD_zero] at hout
  by_cases z : a1 = 0#64
  · rw [z] at hout ⊢
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at hout
    rw [hout, h0]
    rfl
  · obtain ⟨j, hj, hj'⟩ := step_down z
    have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [z]
    rw [hout, ite_eq_left (decide_eq_true z), hans]
    obtain ⟨x, hx⟩ : ∃ x, x = crossingAt mem a0 := ⟨_, rfl⟩
    have list : crossingsAt mem (j + 1) a0 = x :: crossingsAt mem j (a0 + 5#64) := by rw [hx]; rfl
    have rdata : data.v V = x.data := by rw [hx, hdata on, hq, ep]; rfl
    have rtag : V tag.id = x.kind := by rw [hx, (htag on).2, ht, ep]; rfl
    have hhit' : (V hit.id).getLsbD 0 = ((x.kind == kBack) && (x.data == ⟨V 2, 0#64, 0#64, 0#64⟩)) := by
      rw [hhit, BitVec.getLsbD_and, href, maskOf_getLsbD_zero, hours, rtag, hb, rdata]
      have hd : DW.v V ⟨seq, zero, zero, zero⟩ = ⟨V 2, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, eseq, h0]
      rw [hd]
      by_cases h1 : x.kind = kBack <;> by_cases h2 : x.data = ⟨V 2, 0#64, 0#64, 0#64⟩ <;> simp [h1, h2]
    rw [hj, list]
    unfold wentBack
    rw [List.any_cons]
    by_cases hmatch : ((x.kind == kBack) && (x.data == ⟨V 2, 0#64, 0#64, 0#64⟩)) = true
    · simp only [hhit', hmatch, ite_true, o1, Bool.true_or]
    · have hfalse : ((x.kind == kBack) && (x.data == ⟨V 2, 0#64, 0#64, 0#64⟩)) = false :=
        Bool.eq_false_iff.mpr hmatch
      simp only [hhit', hfalse, Bool.false_eq_true, ite_false, Bool.false_or]
      have hskip' : (V skip.id).getLsbD 0 = true := by
        rw [hskip, BitVec.getLsbD_not, hhit', hfalse]; rfl
      have on2 : ((true && (V more.id).getLsbD 0) && (V skip.id).getLsbD 0) = true := by
        rw [on, hskip']; rfl
      have c := crest on2 rfl
      dsimp only at c
      rw [hself, show (BitVec.ofNat 64 rSpanReturned).toNat = rSpanReturned from rfl, spanC_returned] at c
      have c2 := c.2
      simp only [List.map_cons, List.getD_cons_zero, eseq] at c2
      rw [hnext, ep, hleft, o1, hj'] at c2
      exact c2

set_option maxHeartbeats 4000000 in
theorem spanRecord_region (fixed : Dg) (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanRecordSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hv : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hseq : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  have href : V 15 = cs.getD 13 0#64 := hvc 13 (by decide)
  have hcalls : V 16 = cs.getD 14 0#64 := hvc 14 (by decide)
  clear hvc
  rw [spanC_record]
  show SemBWP mem sponge _ V _ true _ es₁ spanRecordProg (fun o _ _ => cs.length = 16 ∧ (a1 ≠ 0#64 →
    ∃ ds : List Crossing,
      SpanTaken H (cs.getD 13 0#64) (cs.getD 12 0#64) (recordsAt mem a1.toNat a0) ds ∧
      (∀ r ∈ recordsAt mem a1.toNat a0, r.SpanCarried Q) ∧
      ChainIn H Q (dgAt cs 0) (inBlocks ds) ∧ chainFrom H (dgAt cs 0) (inBlocks ds) = dgAt cs 4 ∧
      (List.range 5).map (spineWord mem (V o.id)) =
        (linked keccakF24 (dgAt cs 8) (recordsAt mem a1.toNat a0)).words ++
          [cs.getD 14 0#64 + w64 (spanCalls (spanTapeExits mem) (cs.getD 12 0#64) ds)]))
  rw [← ha, ← ht, ← hv, ← hseq, ← href, ← hcalls]
  unfold spanRecordProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  sv3a_carry seq h3
  sv3a_carry ref h4
  sv3a_carry calls h5
  bstep zero h0
  bstep one o1
  sv3a_read sq posted r0
  bstep p₁ q1
  bfrag sv3a_readPair (by wlt) with mint i1
  bstep p₃ q3
  sv3a_read amount kd r3
  bstep p₄ q4
  bfrag sv3a_readPair (by wlt) with refund i4
  bstep p₆ q6
  bfrag sv3a_readPair (by wlt) with recipient i6
  bstep p₈ q8
  bfrag sv3a_readPair (by wlt) with payload i8
  bstep u1 s1
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, s2⟩
  have s2 := s2 rfl
  bfrag sv3a_someD (by dlt) with tok t1
  bstep dec d1
  bstep d8 d2
  bstep five d3
  bstep tk d4
  bstep mask dmask
  bstep kind dkind
  bstep publicTx dpub
  bstep native dnat
  bstep forced dfor
  bstep nativeKind dnk
  bstep ckind d5
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with nativeWhat wnat
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with what w1
  refine bwp_withGuard_bind (by wlt) fun g_f _ _ _ _ => ?_
  bstep h9 hh9
  sv3a_read nm_ names hnm
  bstep countsAt hca
  sv3a_read nr_ exits hexits
  bstep xt hxt
  sv3a_read tape ct_ htape
  bstep scan hscan
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).step ?_
  intro sentBack _ _ _ ⟨_, _, cscan, _⟩
  refine (SemBWP.of_semWP (wp_subW (by wlt) (by wlt))).weaken ?_
  intro extra _ _ _ ⟨_, _, _, hextra⟩
  bstep increment hinc
  bstep calls' hcalls'
  bfrag hashD_bwp hs (by dlt) (by dlt) with data w2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with acc' w3
  bstep tag g1
  bstep top g2
  refine SemBWP.step (sv3a_twoBlocksK hk (by sv3a_lt) (by wlt) h0) ?_
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  have bk := headD_lt lo ho
  have vk := headD_v (V := V) lo
  (try dsimp only)
  generalize headD o = k' at bk vk ⊢
  have ⟨_, _, _, _⟩ := bk
  bstep seq' n1
  bstep n' n2
  bstep more m1
  bstep r r1
  bstep p' n3
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro o₁ _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f1⟩
  bstep s4 a4
  bstep s3' a3
  bstep s2' a2
  bstep s1' a1'
  bstep s0 a0'
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  refine ⟨hcs, fun nz => ?_⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  have h3 : V seq.id = V 14 := h3
  have h4 : V ref.id = V 15 := h4
  have h5 : V calls.id = V 16 := h5
  obtain ⟨j, hj, hj'⟩ := step_down nz
  rw [en, o1] at n2
  rw [← n2] at hj'
  rw [ep] at n3
  rw [h3, o1] at n1
  obtain ⟨R, hR⟩ : ∃ R, R = recordAt mem a0 := ⟨_, rfl⟩
  have rsq : V sq.id = R.seq := by rw [hR, r0.1, ep]; rfl
  have rpo : V posted.id = R.posted := by rw [hR, r0.2, ep]; rfl
  have rmi : mint.v V = R.mint := by rw [hR, i1, q1, ep]; rfl
  have ram : V amount.id = R.amount := by rw [hR, r3.1, q3, ep]; rfl
  have rkd : V kd.id = R.kindDec := by rw [hR, r3.2, q3, ep]; rfl
  have rre : refund.v V = R.refund := by rw [hR, i4, q4, ep]; rfl
  have rto : recipient.v V = R.recipient := by rw [hR, i6, q6, ep]; rfl
  have rpa : payload.v V = R.payload := by rw [hR, i8, q8, ep]; rfl
  have list : recordsAt mem (j + 1) a0 = R :: recordsAt mem j (a0 + 10#64) := by rw [hR]; rfl
  -- The crossing it enters as, and its forced-call flag.
  have t1 : (V tok.id).getLsbD 0 = decide (R.mint ≠ Dg.zero) := by rw [t1, maskOf_getLsbD_zero, rmi]
  have hpub : (V publicTx.id).getLsbD 0 = decide (R.kind = 1#64) := by
    rw [dpub, maskOf_getLsbD_zero, dkind, rkd, dmask, o1]; rfl
  have hfor : (V forced.id).getLsbD 0 = decide (R.mint = Dg.zero ∧ R.kind = 1#64) := by
    rw [dfor, BitVec.getLsbD_and, dnat, BitVec.getLsbD_not, t1, hpub]
    by_cases m : R.mint = Dg.zero <;> by_cases k : R.kind = 1#64 <;> simp [m, k]
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have enters : SpanEntersAs H R ⟨R.recipient, R.amount, V ckind.id, data.v V⟩ ∧ R.SpanCarried Q := by
    unfold SpanEntersAs spanCrossing Record.SpanCarried
    rw [w1, wnat, t1, hfor, vz, rmi, rre, rpa] at w2
    by_cases m : R.mint = Dg.zero
    · have off : decide (R.mint ≠ Dg.zero) = false := by simp [m]
      simp only [off, Bool.false_eq_true, ite_false] at w2 t1
      by_cases k : R.kind = 1#64
      · have ftrue : decide (R.mint = Dg.zero ∧ R.kind = 1#64) = true := decide_eq_true ⟨m, k⟩
        simp only [ftrue, ite_true] at w2 hfor
        have ek : V ckind.id = kCall := by simp only [d5, t1, Bool.false_eq_true, ite_false, dnk, hfor, ite_true, o1]; rfl
        simp only [m, k, ite_true, ek, w2.1]
        exact ⟨rfl, w2.2⟩
      · have ffalse : decide (R.mint = Dg.zero ∧ R.kind = 1#64) = false := decide_eq_false (fun ⟨_, h⟩ => k h)
        simp only [ffalse, Bool.false_eq_true, ite_false] at w2 hfor
        have ek : V ckind.id = kValue := by simp only [d5, t1, Bool.false_eq_true, ite_false, dnk, hfor, h0]; rfl
        simp only [m, k, ite_true, ite_false, ek, w2.1]
        exact ⟨rfl, w2.2⟩
    · have on : decide (R.mint ≠ Dg.zero) = true := by simp [m]
      simp only [on, ite_true] at w2 t1
      have ek : V ckind.id = tokenKind R.decimals := by simp only [d5, t1, ite_true, d4, d3, d2, d1, rkd]; rfl
      simp only [m, ite_false, ek, w2.1]
      exact ⟨rfl, w2.2⟩
  -- The increment to `calls'` matches `spanCalls` for this crossing.
  let x : Crossing := ⟨R.recipient, R.amount, V ckind.id, data.v V⟩
  have hcalls_step : V calls'.id = V 16 + w64 (if x.kind = kCall ∧ wentBack (spanTapeExits mem) (V 14) = false then 1 else 0) := by
    have hkcall : x.kind = kCall ↔ R.mint = Dg.zero ∧ R.kind = 1#64 := by
      have hx : x = spanCrossing H R := enters.1.symm
      rw [hx]; exact spanCrossing_kind_kCall H R
    rw [hcalls', h5, hinc, hfor]
    by_cases hf : R.mint = Dg.zero ∧ R.kind = 1#64
    · have ftrue : decide (R.mint = Dg.zero ∧ R.kind = 1#64) = true := decide_eq_true hf
      have on_f : (true && (V forced.id).getLsbD 0) = true := by rw [hfor, ftrue]; rfl
      have cs_res := cscan on_f rfl
      dsimp only at cs_res
      rw [hscan, show (BitVec.ofNat 64 rSpanReturned).toNat = rSpanReturned from rfl, spanC_returned] at cs_res
      have hwb : crossingsAt mem (V exits.id).toNat (V tape.id) = spanTapeExits mem := by
        have hnm' := (hnm on_f).2
        have hex' := (hexits on_f).2
        have htp' := (htape on_f).1
        rw [htp', hex', hxt, hca, hnm', hh9]
        rfl
      have hsb : V sentBack.id = if wentBack (spanTapeExits mem) (V 14) then 1#64 else 0#64 := by
        have h2 := cs_res.2
        simp only [List.map_cons, List.getD_cons_zero, h3, hwb] at h2
        exact h2
      rw [ite_eq_left ftrue, hextra, o1, hsb]
      have hk' : x.kind = kCall := hkcall.2 hf
      cases hwb' : wentBack (spanTapeExits mem) (V 14) <;> simp [hk', w64]
    · have ffalse : decide (R.mint = Dg.zero ∧ R.kind = 1#64) = false := decide_eq_false hf
      have hnk : ¬(x.kind = kCall) := fun h => hf (hkcall.1 h)
      simp [ffalse, hnk, h0, w64]
  -- Tail of records.
  have tail : ∃ ds : List Crossing,
      SpanTaken H (V 15) (V 14 + 1#64) (recordsAt mem j (a0 + 10#64)) ds ∧
      (∀ r ∈ recordsAt mem j (a0 + 10#64), r.SpanCarried Q) ∧
      ChainIn H Q (acc'.v V) (inBlocks ds) ∧ chainFrom H (acc'.v V) (inBlocks ds) = DW.v V (dwAt 6) ∧
      (List.range 5).map (spineWord mem (V out.id)) =
        (linked keccakF24 (k'.v V) (recordsAt mem j (a0 + 10#64))).words ++
          [V calls'.id + w64 (spanCalls (spanTapeExits mem) (V 14 + 1#64) ds)] := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      refine ⟨[], .nil _, fun _ h => absurd h List.not_mem_nil, trivial, f1 tt, ?_⟩
      rw [hout, off, show spanCalls (spanTapeExits mem) (V 14 + 1#64) [] = 0 from rfl,
        show w64 0 = 0#64 from rfl, BitVec.add_zero]
      exact sv3a_spine (a0' tt) (a1' tt) (a2 tt) (a3 tt) (a4 tt)
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1, show (BitVec.ofNat 64 rSpanRecord).toNat = rSpanRecord from rfl, spanC_record] at c
      have next : ∃ ds : List Crossing,
          SpanTaken H (V ref.id) (V seq'.id) (recordsAt mem (V n'.id).toNat (V p'.id)) ds ∧
          (∀ r ∈ recordsAt mem (V n'.id).toNat (V p'.id), r.SpanCarried Q) ∧
          ChainIn H Q (acc'.v V) (inBlocks ds) ∧ chainFrom H (acc'.v V) (inBlocks ds) = DW.v V (dwAt 6) ∧
          (List.range 5).map (spineWord mem (V o₁.id)) =
            (linked keccakF24 (k'.v V) (recordsAt mem (V n'.id).toNat (V p'.id))).words ++
              [V calls'.id + w64 (spanCalls (spanTapeExits mem) (V seq'.id) ds)] :=
        c.2 z'
      rw [hj', n3, n1, h4] at next
      rw [hout, on]
      exact next
  obtain ⟨ds, taken, carriedAll, cin, ce, words⟩ := tail
  have blocks : [recipient, data, (⟨one, amount, ckind, zero⟩ : DW)].map (DW.v V) = x.blocks 1#64 := by
    simp only [x, List.map_cons, List.map_nil, dwv, rto, ram, o1, h0, Crossing.blocks]
  rw [blocks] at w3
  rw [w3.1] at cin ce
  have link : k'.v V = kLink keccakF24 (DW.v V (dwAt 10)) R := by
    rw [vk, vo]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, sv3a_wires, rsq, rpo, rmi, ram, rre, rto, rkd, rpa, g1, g2, o1, h0]
    rfl
  rw [link, hcalls_step, BitVec.add_assoc] at words
  have hwadd : ∀ a b : Nat, w64 a + w64 b = w64 (a + b) := fun a b => (BitVec.ofNat_add a b).symm
  rw [hwadd] at words
  rw [hj, list]
  refine ⟨x :: ds, .cons ?_ ?_ enters.1 taken, List.forall_mem_cons.2 ⟨enters.2, carriedAll⟩, ?_, ?_, ?_⟩
  · rw [← rsq, s1, h3]
  · rw [← rpo, ← h4]; exact s2
  · rw [sv3a_inBlocks]; exact ChainIn.append.2 ⟨w3.2, cin⟩
  · rw [sv3a_inBlocks, chainFrom_append]; exact ce
  · exact words

set_option maxHeartbeats 4000000 in
theorem spanOut_region (fixed : Dg) (hs : IsComp H Q sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanOutSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsum : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc
  rw [spanC_out]
  show SemBWP mem sponge _ V _ true _ es₁ spanOutProg (fun o _ _ => cs.length = 10 ∧ (a1 ≠ 0#64 →
    (cs.getD 8 0#64).toNat < lim →
    ChainIn H Q (dgAt cs 0) (outBlocks (crossingsAt mem a1.toNat a0)) ∧ chainFrom H (dgAt cs 0) (outBlocks (crossingsAt mem a1.toNat a0)) = dgAt cs 4 ∧
      (V o.id).toNat = (cs.getD 8 0#64).toNat + solTotal ((crossingsAt mem a1.toNat a0).map exitLeaf) ∧ (V o.id).toNat < lim))
  rw [← ha, ← ht, ← hsum]
  unfold spanOutProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  sv3a_carry sum h3
  bstep zero h0
  bstep one o1
  bstep two o2
  bfrag sv3a_readPair (by wlt) with to i0
  bstep p₂ q2
  bfrag sv3a_readPair (by wlt) with data i2
  bstep p₄ q4
  sv3a_read amt kind r4
  bfrag chainM_bwp hs _ (by dlt) (by dall) with acc' w3
  bstep low t1
  bstep kb t2
  bstep five t3
  sv3a_xor t t4
  sv3a_isz tok t5
  bfrag sv3a_someD (by dlt) with minted t6
  bstep other t7
  bstep add t8
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l1⟩
  have l1 := l1 rfl
  bstep sum' t9
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l2⟩
  have l2 := l2 rfl
  bstep n' n2
  bstep more m1
  bstep r r1
  bstep p' n3
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (by sv3a_lt)).weaken ?_
  intro o₁ _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f1⟩
  refine .pure fun _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, hout⟩
  refine ⟨hcs, fun nz small => ?_⟩
  have ep : V p.id = a0 := h1.2.trans e0
  have en : V n.id = a1 := h2.trans e1
  have h3 : V sum.id = V 10 := h3
  obtain ⟨j, hj, hj'⟩ := step_down nz
  rw [en, o1] at n2
  rw [← n2] at hj'
  rw [ep] at n3
  obtain ⟨x, hx⟩ : ∃ x, x = crossingAt mem a0 := ⟨_, rfl⟩
  have rto : to.v V = x.to := by rw [hx, i0, ep]; rfl
  have rda : data.v V = x.data := by rw [hx, i2, q2, ep]; rfl
  have ram : V amt.id = x.n := by rw [hx, r4.1, q4, ep]; rfl
  have rki : V kind.id = x.kind := by rw [hx, r4.2, q4, ep]; rfl
  have list : crossingsAt mem (j + 1) a0 = x :: crossingsAt mem j (a0 + 5#64) := by rw [hx]; rfl
  have tail : ChainIn H Q (acc'.v V) (outBlocks (crossingsAt mem j (a0 + 5#64))) ∧
      chainFrom H (acc'.v V) (outBlocks (crossingsAt mem j (a0 + 5#64))) = DW.v V (dwAt 6) ∧
      (V out.id).toNat = (V sum'.id).toNat + solTotal ((crossingsAt mem j (a0 + 5#64)).map exitLeaf) ∧ (V out.id).toNat < lim := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      rw [hout, off]
      exact ⟨trivial, f1 tt, rfl, l2⟩
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1, show (BitVec.ofNat 64 rSpanOut).toNat = rSpanOut from rfl, spanC_out] at c
      have next : ChainIn H Q (acc'.v V) (outBlocks (crossingsAt mem (V n'.id).toNat (V p'.id))) ∧
          chainFrom H (acc'.v V) (outBlocks (crossingsAt mem (V n'.id).toNat (V p'.id))) = DW.v V (dwAt 6) ∧
          (V o₁.id).toNat = (V sum'.id).toNat + solTotal ((crossingsAt mem (V n'.id).toNat (V p'.id)).map exitLeaf) ∧ (V o₁.id).toNat < lim :=
        c.2 z' l2
      rw [hj', n3] at next
      rw [hout, on]
      exact next
  obtain ⟨cin, ce, total, fits⟩ := tail
  have blocks : [to, data, (⟨two, amt, kind, zero⟩ : DW)].map (DW.v V) = x.blocks 2#64 := by
    simp only [List.map_cons, List.map_nil, dwv, rto, rda, ram, rki, o2, h0, Crossing.blocks]
  rw [blocks] at w3
  rw [w3.1] at cin ce
  have eadd : (V add.id).toNat = if x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero then 0 else x.n.toNat := by
    have bit : (V other.id).getLsbD 0 = decide (x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero) := by
      rw [t7, BitVec.getLsbD_and, t5, t6, maskOf_getLsbD_zero, maskOf_getLsbD_zero, t4, t3, t2, t1, rki, rda, Bool.decide_and]
      simp only [BitVec.xor_eq_zero_iff]
    rw [t8, bit, h0, ram]
    by_cases c : x.kind &&& 0xff#64 = 5#64 ∧ x.data ≠ Dg.zero
    · rw [ite_eq_left c, ite_eq_left (decide_eq_true c)]; rfl
    · rw [ite_eq_right c, ite_eq_right (by rw [decide_eq_false c]; decide)]
  have esum : (V sum'.id).toNat = (V 10).toNat + (V add.id).toNat := by
    have a := lt_lim small
    have b := lt_lim l1
    rw [t9, h3, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hj, list]
  refine ⟨?_, ?_, ?_, fits⟩
  · rw [sv3a_outBlocks]; exact ChainIn.append.2 ⟨w3.2, cin⟩
  · rw [sv3a_outBlocks, chainFrom_append]; exact ce
  · rw [total, esum, eadd, sv3a_solTotal, Nat.add_assoc]

/-! ## Regions 13 & 14 (`spanNodeSrc`, `spanLeafSrc`) -/

set_option maxHeartbeats 4000000 in
theorem spanLeaf_region (fixed : Dg) (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanLeafSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ v0 _ hvc
  have hb : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hn : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have hv : DW.v V (dwAt 4) = dgAt cs 2 := Dg.ext (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide))
  clear hvc
  rw [spanC_leaf]
  show SemBWP mem sponge _ V _ true _ es₁ leafProg (fun r _ _ => leafC mem a0 a1 cs (V r.id))
  unfold leafProg
  dsimp only
  mstep i i0
  mstep base i1
  mstep n i2
  bstep zero h0
  bstep one h1
  bstep has hhas
  bstep i4 i3
  bstep i5 i4'
  bstep p i5'
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (sv3b_readPair (by wlt)) ?_
  intro to_ _ _ _ ⟨_, bto, r1⟩
  have ⟨_, _, _, _⟩ := bto
  bstep p₂ r2
  bfrag sv3b_readPair (by wlt) with data r3
  bstep p₄ r4
  bstep ak r5
  refine .pure fun _ _ _ => ?_
  dsimp only
  bstep low k1
  bstep kb k2
  bstep five k3
  sv3b_xor t k4
  sv3b_isZero tok k5
  sv3b_xor c k6
  sv3b_isZero call k7
  sv3b_isZero val k8
  bstep s0 s0'
  bstep s1 s1'
  bstep s2 s2'
  bstep s3 s3'
  sv3b_xor e0 e0'
  sv3b_xor e1 e1'
  sv3b_xor e2 e2'
  sv3b_xor e3 e3'
  bstep e4 e4'
  bstep e5 e5'
  bstep e6 e6'
  sv3b_isZero named n1
  bstep sw n2
  bstep ones n3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with who w1
  bstep tc w2
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with recipient w3
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with mint w4
  bstep d8 w5
  bstep dec w6
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with ch w7
  bstep tag t1
  bstep top t2
  refine SemBWP.step (sv3b_twoBlocksK hk ?_ (by wlt) h0) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((((((rfl | hw) | rfl) | hw) | (rfl | rfl)) | hw) | hw) | rfl) | ⟨_, rfl⟩) | rfl
    all_goals first
      | omega
      | exact wires_lt (by dlt) _ hw
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  bfrag muxD_bwp (by wlt) (headD_lt lo ho) (by dlt) with leaf l1
  bfrag allocD_bwp (by dlt) with r l2
  refine .pure fun _ _ _ => ⟨hcs, fun _ _ => ?_⟩
  refine Eq.trans l2 ?_
  have ei : V i.id = a0 := i0.trans v0
  have eb : V base.id = cs.getD 0 0#64 := i1.trans hb
  have en : V n.id = cs.getD 1 0#64 := i2.trans hn
  rw [hhas, ei, en] at l1 r1 r3 r5
  rw [maskOf_getLsbD_zero] at l1 r1 r3 r5
  by_cases h : a0.toNat < (cs.getD 1 0#64).toNat
  · have on : (true && decide (a0.toNat < (cs.getD 1 0#64).toNat)) = true := by rw [decide_eq_true h]; rfl
    have ep : V p.id = cs.getD 0 0#64 + w64 (5 * a0.toNat) := by
      rw [i5', i4', i3, ei, eb]; exact sv3b_addr _ _
    have r1 := r1 on
    have r3 := r3 on
    have r5 := r5 on
    dsimp only [W.toConsPtr] at r5
    rw [ep] at r1 r2 r4
    rw [r2] at r3
    rw [r4] at r5
    rw [l1, ite_eq_left (decide_eq_true h), headD_v lo, vo, sv3b_leaf_at _ _ _ h]
    have xto : to_.v V = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).to := r1
    have xdata : data.v V = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).data := r3
    have xn : V ak.1.id = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).n := r5.1
    have xkind : V ak.2.id = (crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat))).kind := r5.2
    generalize crossingAt mem (cs.getD 0 0#64 + w64 (5 * a0.toNat)) = x at xto xdata xn xkind ⊢
    have T : (V tok.id).getLsbD 0 = x.token := by
      rw [k5, maskOf_getLsbD_zero, k4, k2, k1, k3, xkind]
      exact decide_eq_decide.2 BitVec.xor_eq_zero_iff
    have C : (V call.id).getLsbD 0 = decide (x.kind = kCall) := by
      rw [k7, maskOf_getLsbD_zero, k6, h1, xkind]
      exact decide_eq_decide.2 BitVec.xor_eq_zero_iff
    have Z : (V val.id).getLsbD 0 = decide (x.kind = kValue) := by
      rw [k8, maskOf_getLsbD_zero, xkind]; rfl
    have S : (V named.id).getLsbD 0 = decide (x.to = settlerKey) := by
      rw [n1, maskOf_getLsbD_zero, e6', e4', e5', e0', e1', e2', e3', s0', s1', s2', s3', ← xto]
      refine decide_eq_decide.2 ?_
      rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
        BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; exact Dg.ext a b c d
      · intro e; exact ⟨⟨congrArg Dg.a e, congrArg Dg.b e⟩, congrArg Dg.c e, congrArg Dg.d e⟩
    have vones : DW.v V ⟨ones, ones, ones, ones⟩ = settlerSentinel := by simp only [DW.v, n3]; rfl
    have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
    rw [n2, BitVec.getLsbD_and, S, Z, vones, xto] at w1
    rw [w2, BitVec.getLsbD_or, T, C, xto, w1] at w3
    rw [T, xdata, vz] at w4
    rw [T, w5, xkind, h0] at w6
    rw [C, xdata, vz] at w7
    have w6 : V dec.id = if x.token then x.kind >>> 8 else 0#64 := w6
    have ew : w64 a0.toNat = a0 := by simp [w64]
    rw [kLeaf, sv3b_exitLeaf x, ew]
    refine congrArg (fun s => headDg (twoBlocks keccakF24 s)) ?_
    simp only [leafBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, sv3b_wires, hv, w3, w4, w6, w7, xn, ei, t1, t2, h0, h1, padOne]
  · rw [l1, ite_eq_right (fun e => h (of_decide_eq_true e)), dw0 h0, sv3b_leaf_past _ _ _ (Nat.le_of_not_lt h)]
    rfl

theorem span_node_child {fixed : Dg} {mem : Heap} {d : Nat} (le : d ≤ 10) {k x ret n b f f' : Word} {v : Dg}
    (ek : k = if d = 0 then w64 rSpanLeaf else w64 rSpanNode)
    (c : ContractCallOk (spanContracts fixed H Q) mem ⟨k, x, w64 (2 ^ d), f, ret, f', 0#64, [b, n] ++ v.words⟩) (hn : n.toNat ≤ 2048)
    (fit : x.toNat + 2 ^ d ≤ 2048) : recAt mem ret = treeRoot3 keccakF24 d ((leavesAt mem v n.toNat b).drop x.toNat) := by
  have c := c rfl
  dsimp only at c
  by_cases z : d = 0
  · subst z
    rw [ek, ite_eq_left rfl, show (w64 rSpanLeaf).toNat = rSpanLeaf from rfl, spanC_leaf] at c
    exact c.2 hn (by omega)
  · rw [ek, ite_eq_right z, show (w64 rSpanNode).toNat = rSpanNode from rfl, spanC_node] at c
    exact c.2 hn d (by omega) (by omega) rfl fit

set_option maxHeartbeats 4000000 in
theorem spanNode_region (fixed : Dg) (hk : MlDsaBook.IsPerm sponge) :
    RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) spanNodeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ v0 v1 hvc
  have hb : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have hn : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have hv : DW.v V (dwAt 4) = dgAt cs 2 := Dg.ext (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide))
  clear hvc
  rw [spanC_node]
  show SemBWP mem sponge _ V _ true _ es₁ spanNodeProg (fun r _ _ => nodeC mem a0 a1 cs (V r.id))
  unfold spanNodeProg
  dsimp only
  mstep i i0
  mstep span i1
  mstep base i2
  mstep n i3
  bstep zero h0
  bstep one h1
  bstep half h2
  sv3b_xor h h3
  sv3b_isZero leaves h4
  bstep rl h5
  bstep rn h6
  bstep child h7
  have carry : ∀ m, 9 ≤ m → base.id < m → n.id < m → ∀ w ∈ [base, n] ++ (dwAt 4).wires, w.id < m := by
    intro m hm b1 b2 w hw
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
    · exact wires_lt (by dlt) _ hw
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carry _ (by omega) (by omega) (by omega))) ?_
  intro lp _ _ _ ⟨_, _, c1, _⟩
  bfrag readD_bwp (by wlt) with l l1
  bstep j j1
  bstep any j2
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carry _ (by omega) (by omega) (by omega))) ?_
  intro rp _ _ _ ⟨_, _, c2, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro r₀ _ _ _ ⟨_, _, r1⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with r r2
  bfrag sv3b_nodeM hk (by dlt) (by dlt) (by wlt) (by wlt) h0 h1 with x x1
  bfrag allocD_bwp (by dlt) with ret x2
  refine .pure fun _ _ _ => ⟨hcs, fun few d d1 d2 ed fit => ?_⟩
  refine Eq.trans x2 ?_
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have two : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have ei : V i.id = a0 := i0.trans v0
  have eb : V base.id = cs.getD 0 0#64 := i2.trans hb
  have en : V n.id = cs.getD 1 0#64 := i3.trans hn
  have eh : V half.id = w64 (2 ^ d) := by
    rw [h2, i1, v1, ed]; exact sv3b_half d (by omega)
  have ek : V child.id = if d = 0 then w64 rSpanLeaf else w64 rSpanNode := by
    rw [h7, h4, maskOf_getLsbD_zero, h3, eh, h1, sv3b_isLeaf d (by omega), h5, h6]
    by_cases z : d = 0 <;> simp [z, w64]
  have ej : (V j.id).toNat = a0.toNat + 2 ^ d := by
    rw [j1, eh, ei, BitVec.toNat_add, w64_toNat (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have c1 := c1 rfl
  rw [eh] at c1 c2
  have left := span_node_child (d := d) (by omega) (v := DW.v V (dwAt 4)) (b := V base.id) (n := V n.id) ek c1 (by rw [en]; exact few) (by rw [ei]; omega)
  rw [← l1, hv, eb, en, ei] at left
  have dd : ∀ l : List Dg, (l.drop a0.toNat).drop (2 ^ d) = l.drop (a0.toNat + 2 ^ d) := fun l => by simp [List.drop_drop, Nat.add_comm]
  have right : r.v V = treeRoot3 keccakF24 d ((leavesAt mem (dgAt cs 2) (cs.getD 1 0#64).toNat (cs.getD 0 0#64)).drop (a0.toNat + 2 ^ d)) := by
    rw [j2, ei, en, maskOf_getLsbD_zero] at r2 r1 c2
    by_cases some_ : a0.toNat < (cs.getD 1 0#64).toNat
    · have on : (true && decide (a0.toNat < (cs.getD 1 0#64).toNat)) = true := by rw [decide_eq_true some_]; rfl
      have rr := span_node_child (d := d) (by omega) (v := DW.v V (dwAt 4)) (b := V base.id) (n := V n.id) ek (c2 on) (by rw [en]; exact few) (by rw [ej]; omega)
      rw [← r1 on, hv, eb, en, ej] at rr
      rw [r2, ite_eq_left (decide_eq_true some_)]; exact rr
    · have none_ := Nat.le_of_not_lt some_
      rw [r2, ite_eq_right (fun e => some_ (of_decide_eq_true e)), left, sv3b_leaf_past _ _ _ none_, sv3b_leaf_past _ _ _ (Nat.le_trans none_ (Nat.le_add_right _ _))]
  rw [x1, left, right, treeRoot3, treeRoot3_take, dd]

/-! ## All non-entry regions (`0..8` trivial, `10..18` verified) -/

theorem custodySpanBook_ids (fixed : Dg) : (custodySpanBook fixed).srcs.map (·.regionId) = List.range 19 := by
  show (TransparentMachine.machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, TransparentMachine.ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots rSpanSettle "ssq_span_settle" 1 8 (spanSettleProg fixed)
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots rSpanChain "ssq_fold_chain" 1 8 (Fold.chainProg rSpanChain)
  obtain ⟨e11, _, _, _⟩ := semRegionC_no_slots rSpanRecord "ssq_span_record" 1 16 spanRecordProg
  obtain ⟨e12, _, _, _⟩ := semRegionC_no_slots rSpanOut "ssq_span_out" 1 10 spanOutProg
  obtain ⟨e13, _, _, _⟩ := semRegionC_no_slots rSpanNode "ssq_span_node" 1 6 spanNodeProg
  obtain ⟨e14, _, _, _⟩ := semRegionC_no_slots rSpanLeaf "ssq_span_leaf" 1 6 leafProg
  obtain ⟨e15, _, _, _⟩ := semRegionC_no_slots rSpanMember "ssq_span_member" 1 14 spanMemberProg
  obtain ⟨e16, _, _, _⟩ := semRegionC_no_slots rSpanClimb "ssq_span_climb" 1 9 spanClimbProg
  obtain ⟨e17, _, _, _⟩ := semRegionC_no_slots rSpanSig "ssq_span_sig" 1 9 spanSigProg
  obtain ⟨e18, _, _, _⟩ := semRegionC_no_slots rSpanReturned "ssq_span_returned" 1 1 spanReturnedProg
  simp only [spanSettleSrc, spanChainSrc, spanRecordSrc, spanOutSrc, spanNodeSrc, spanLeafSrc, spanMemberSrc, spanClimbSrc, spanSigSrc, spanReturnedSrc,
    List.map_cons, List.map_nil, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
  rfl

/-- Every region of `custodySpanBook fixed` meets `spanContracts` (`0..9` trivially, `10..18` substantively). -/
theorem custodySpanBook_helper_regions (fixed : Dg) (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge) :
    ∀ src ∈ (custodySpanBook fixed).srcs, RegionSatisfiesContract (custodySpanBook fixed) sponge (spanContracts fixed H Q) src := by
  have hid := custodySpanBook_ids fixed
  have key := TransparentMachine.has_of (custodySpanBook fixed) 19 (by decide) hid
  intro src hm
  have hlt : src.regionId < 19 := by
    have := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [hid, List.mem_range] at this
    exact this
  by_cases h10 : src.regionId = rSpanChain
  · rw [key rSpanChain _ rfl src hm (by rw [h10])]; exact spanChain_region fixed hs
  by_cases h11 : src.regionId = rSpanRecord
  · rw [key rSpanRecord _ rfl src hm (by rw [h11])]; exact spanRecord_region fixed hs hk
  by_cases h12 : src.regionId = rSpanOut
  · rw [key rSpanOut _ rfl src hm (by rw [h12])]; exact spanOut_region fixed hs
  by_cases h13 : src.regionId = rSpanNode
  · rw [key rSpanNode _ rfl src hm (by rw [h13])]; exact spanNode_region fixed hk
  by_cases h14 : src.regionId = rSpanLeaf
  · rw [key rSpanLeaf _ rfl src hm (by rw [h14])]; exact spanLeaf_region fixed hk
  by_cases h15 : src.regionId = rSpanMember
  · rw [key rSpanMember _ rfl src hm (by rw [h15])]; exact spanMember_region fixed hs
  by_cases h16 : src.regionId = rSpanClimb
  · rw [key rSpanClimb _ rfl src hm (by rw [h16])]; exact spanClimb_region fixed hs
  by_cases h17 : src.regionId = rSpanSig
  · rw [key rSpanSig _ rfl src hm (by rw [h17])]; exact spanSig_region fixed hs
  by_cases h18 : src.regionId = rSpanReturned
  · rw [key rSpanReturned _ rfl src hm (by rw [h18])]; exact spanReturned_region fixed
  intro mem a0 a1 fuelIn cs rs _ _ _
  show spanContracts fixed H Q src.regionId mem a0 a1 cs _
  simp [spanContracts, h10, h11, h12, h13, h14, h15, h16, h17, h18]

/-- Every record that derives in `custodySpanBook fixed` meets its helper contract in `spanContracts`. -/
theorem custodySpanBook_helper_all (fixed : Dg) (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge)
    (mem : Heap) (rec : SRec) (hsem : BookSem (custodySpanBook fixed) mem sponge rec) :
    ContractCallOk (spanContracts fixed H Q) mem rec := by
  induction hsem with
  | mk r calls hruns hcalls ih =>
    intro hok
    obtain ⟨src, hsrc, hreg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hlt : src.regionId < 19 := by
      have hm := List.mem_map_of_mem (f := (·.regionId)) hsrc
      rw [custodySpanBook_ids fixed, List.mem_range] at hm
      exact hm
    have hToNat : r.region.toNat = src.regionId := by
      rw [← hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    rw [hToNat, ← hret]
    exact custodySpanBook_helper_regions fixed hs hk src hsrc mem r.arg0 r.arg1 r.fuelIn r.carry rs
      hclen (hst.trans hok) fun qr hqr => ⟨hlogOk qr hqr, fun c hcr => ih c (by
        rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hcr⟩)⟩

/-- An accepted run of `custodySpanBook fixed` on the record lane (`rSpanRecord`) establishes
`Record.SpanCarried Q` for every record read on the inbox tape. -/
theorem spanRecord_carried (fixed : Dg) (hs : IsComp H Q sponge) (hk : MlDsaBook.IsPerm sponge)
    (mem : Heap) (rec : SRec) (hsem : BookSem (custodySpanBook fixed) mem sponge rec)
    (hreg : rec.region = BitVec.ofNat 64 rSpanRecord) (hok : rec.status = 0#64) (hne : rec.arg1 ≠ 0#64) :
    ∀ r ∈ recordsAt mem rec.arg1.toNat rec.arg0, r.SpanCarried Q := by
  have hc := custodySpanBook_helper_all fixed hs hk mem rec hsem hok
  rw [hreg, show (BitVec.ofNat 64 rSpanRecord).toNat = rSpanRecord from rfl, spanC_record] at hc
  obtain ⟨_, _, hcarried, _⟩ := hc.2 hne
  exact hcarried

#assert_std_axioms SpanTaken.length spanCalls_le owes_eq_len_add_spanCalls tokenKind_ne_kCall
  spanCrossing_kind_kCall spanDepositOf_of_no_call SpanEntersAs.entryIs SpanTaken.next
  SpanTaken.taken_of_no_calls spanChain_region spanClimb_region spanSig_region spanClimbM_bwp
  spanSignedM_bwp spanMembersM_bwp spanMember_region spanReturned_region spanRecord_region
  spanOut_region spanLeaf_region spanNode_region custodySpanBook_ids custodySpanBook_helper_regions
  custodySpanBook_helper_all spanRecord_carried

end PanZk.Zkvm.SolanaSquared.Book
