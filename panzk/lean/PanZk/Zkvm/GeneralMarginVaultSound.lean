-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralMarginVault
import PanZk.Zkvm.MarginPlanSound

/-! Whole-book `SemBookWP` soundness for `GeneralMarginVault.book` (`fund` with the
reused 128-bit Farkas certificate regions `8, 1, 2, 3`, and `release` against the
shared `MarginPlan` transaction). -/

namespace PanZk.Zkvm.GeneralVenueBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW sub_word)
open Margin (join readWide product wideAdd_bwp wideLt_bwp wideMux_bwp)

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}


namespace MarginVault

/-- Multi-market release walk over phases `6` (`market`), `7` (`item`), `9` (`doneMarket`),
and `10` (`pay`). Tracks exact 128-bit positive assets and negative debt with no wraparound,
and binds every payout to the `MarginPlan` market digest and every coefficient to `terms`. -/
inductive Walk (H : Comp) (m : Heap) (terms : Dg) (r : Word) :
    Nat → Word → Word → Word → Dg → Dg → Dg → Nat → Nat → Prop
  | market {i : Word} {scope : Dg} {assets debt : Nat} (k : Word)
      (kBounds : 2 ≤ k.toNat ∧ k.toNat ≤ 64)
      (later :
        let pos := w64 (24 + 4 * i.toNat)
        let key := recAt m pos
        let prices := recAt m (pos + 2#64)
        Walk H m terms r 7 i 0#64 k (H (H scope key) ⟨k, 0#64, 0#64, 0#64⟩)
          prices Dg.zero assets debt) :
      Walk H m terms r 6 i 0#64 0#64 scope Dg.zero Dg.zero assets debt
  | item {i j k : Word} {scope expected prices : Dg} {assets debt : Nat} (coeff payout : Word)
      (later :
        let neg := (coeff >>> (63 : Nat)).getLsbD 0
        let mag := if neg then 0#64 - coeff else coeff
        let term := mag.toNat * payout.toNat
        let assets' := assets + if neg then 0 else term
        let debt' := debt + if neg then term else 0
        let scope' := H scope ⟨j, coeff, 0#64, 0#64⟩
        let prices' := H prices ⟨j, payout, 0#64, 0#64⟩
        let phase := if (j + 1#64).toNat < k.toNat then 7 else 9
        Walk H m terms r phase i (j + 1#64) k scope' expected prices' assets' debt') :
      Walk H m terms r 7 i j k scope expected prices assets debt
  | doneMarket {i j k : Word} {scope expected prices : Dg} {assets debt : Nat}
      (matched : expected = prices)
      (later :
        let nextI := i + 1#64
        let phase := if nextI.toNat < (recAt m (w64 18)).b.toNat then 6 else 10
        Walk H m terms r phase nextI 0#64 0#64 scope Dg.zero Dg.zero assets debt) :
      Walk H m terms r 9 i j k scope expected prices assets debt
  | pay {i : Word} {scope : Dg} {assets debt : Nat}
      (termsOk : terms = H (recAt m (w64 8)) scope)
      (owed : Nat)
      (owedEq : owed = if assets < debt then debt - assets else 0)
      (covered : owed ≤ (recAt m (w64 10)).a.toNat)
      (settlement :
        let posted := (recAt m (w64 10)).a
        let rem := posted - w64 owed
        let claimant := recAt m (w64 14)
        let refund := recAt m (w64 16)
        let isOne := (recAt m (w64 18)).c = 1#64
        let claimOnly := isOne ∧ claimant ≠ refund ∧ recAt m (w64 56) = claimant
        let refundOnly := isOne ∧ claimant ≠ refund ∧ recAt m (w64 56) ≠ claimant
        let outAmt :=
          if ¬ isOne ∨ claimant = refund then posted
          else if claimOnly then w64 owed else rem
        let leftAmt := posted - outAmt
        let closed := H terms ⟨posted, 2#64, 0#64, 0#64⟩
        let pending := H (H terms ⟨posted, 2#64, if claimOnly then 1#64 else 2#64, leftAmt⟩)
                         (if claimOnly then refund else claimant)
        let post := if leftAmt = 0#64 then closed else pending
        recAt m (w64 56) = (if refundOnly then refund else claimant) ∧
        recAt m (w64 58) = ⟨if ¬ isOne ∨ claimOnly then w64 owed else if isOne ∧ claimant = refund then posted else rem, 0#64, 0#64, 0#64⟩ ∧
        (¬ isOne → recAt m (w64 60) = refund ∧ recAt m (w64 62) = ⟨rem, 0#64, 0#64, 0#64⟩) ∧
        post = recAt m (w64 22) ∧
        Paid m r post outAmt (0#64 - outAmt) 0#64) :
      Walk H m terms r 10 i 0#64 0#64 scope Dg.zero Dg.zero assets debt

/-- Funding action (`action = 0`): binds `terms = H system position`, enforces nonce 0,
discharges the full 128-bit Farkas certificate `Margin.Accepted` for `system`, and moves
from initial commitment to funded `[posted, 1, 0, 0]`. `Escrow::new` binds `posted` into
both `system` and `position` (`scope`) when constructing the account key. -/
def FundAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let ptr := (m (w64 7)).2
  let system := recAt m ptr
  let position := recAt m (ptr + 2#64)
  let header := recAt m (w64 8)
  terms = H system position ∧
  pre = H terms Dg.zero ∧
  (recAt m (w64 2)).a = 0#64 ∧
  (∃ certRet, Margin.Accepted H m (H system Dg.zero) system certRet) ∧
  Paid m r (H terms ⟨header.c, 1#64, 0#64, 0#64⟩) header.a header.c 0#64

/-- Release action (`action = 1`): opens a valid non-RIGHTS `MarginPlan`, enforces nonce 1,
walks every market and leg against `terms = H system scope` and the committed resolved
payout digests, and settles either both beneficiaries cooperatively or one signing
beneficiary unilaterally while locking any nonzero remainder for Action-2 pickup. -/
def ReleaseAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let plan := recAt m (w64 18)
  let a := recAt m (w64 10)
  let scope0 := chainFrom H ⟨w64 0x4d5247504f533031, plan.b, a.a, a.b⟩
                  [recAt m (w64 12), recAt m (w64 14), recAt m (w64 16)]
  MarginPlan.PlanValid H m plan ∧
  (recAt m (w64 2)).a = 1#64 ∧
  plan.d = 1#64 ∧
  recAt m (w64 20) = MarginPlan.homeOf m ∧
  a.a.toNat < lim ∧ a.b.toNat ≤ 1 ∧
  pre = H terms ⟨a.a, 1#64, 0#64, 0#64⟩ ∧
  Walk H m terms r 6 0#64 0#64 0#64 scope0 Dg.zero Dg.zero 0 0

/-- Unilateral pickup action (`action = 2`, region 11): lets the second beneficiary collect
its remaining share `a.c` after a single-signer release without requiring the other party's
signature or re-observing any partition. -/
def PickupAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 10)
  let recipient := recAt m (w64 12)
  let home := MarginPlan.homeOf m
  let closed := H terms ⟨a.a, 2#64, 0#64, 0#64⟩
  let salt := chainFrom H Dg.zero
    [⟨w64 MarginPlan.tag, 0#64, 1#64, 2#64⟩, home, closed, recipient, ⟨a.c, 0#64, 0#64, 0#64⟩]
  (recAt m (w64 2)).a = 2#64 ∧
  a.a.toNat < lim ∧
  1 ≤ a.b.toNat ∧ a.b.toNat ≤ 2 ∧
  0 < a.c.toNat ∧ a.c.toNat < lim ∧ a.c.toNat ≤ a.a.toNat ∧
  recipient ≠ Dealer.reserved H ∧
  home ≠ recipient ∧
  pre = H (H terms ⟨a.a, 2#64, a.b, a.c⟩) recipient ∧
  recAt m (w64 0) = chainFrom H Dg.zero [H salt Dg.zero, home, recipient] ∧
  Paid m r closed a.c (0#64 - a.c) 0#64

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  ((m (w64 7)).1 = 0#64 ∧ FundAccepted H m pre terms r) ∨
  ((m (w64 7)).1 = 1#64 ∧ ReleaseAccepted H m pre terms r) ∨
  ((m (w64 7)).1 = 2#64 ∧ PickupAccepted H m pre terms r)

def marketStep (H : Comp) (m : Heap) (terms : Dg) (r : Word) (phase : Nat) (i j k : Word)
    (scope expected prices : Dg) (assets debt : Nat) : Prop :=
  (recAt m (w64 18)).b.toNat ≤ 8 →
  (phase = 6 → i.toNat < (recAt m (w64 18)).b.toNat) →
  Walk H m terms r phase i j k scope expected prices assets debt

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r => Margin.rest H m true i cs r
  | 2, m, i, _, cs, r => Margin.rest H m false i cs r
  | 3, m, _, _, cs, r => dgAt cs 0 = dgAt cs 4 ∧ Margin.funding H m (dgAt cs 0) r
  | 4, m, _, p, cs, r => p = (m (w64 7)).2 → FundAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 5, m, _, _, cs, r => ReleaseAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 6, m, i, _, cs, r =>
      marketStep H m (dgAt cs 0) r 6 i 0#64 0#64 (dgAt cs 4) Dg.zero Dg.zero
        (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64))
  | 7, m, j, _, cs, r =>
      marketStep H m (dgAt cs 0) r 7 (cs.getD 20 0#64) j (cs.getD 21 0#64)
        (dgAt cs 4) (dgAt cs 12) (dgAt cs 16)
        (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64))
  | 8, m, _, _, cs, r => Margin.Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 9, m, j, _, cs, r =>
      marketStep H m (dgAt cs 0) r 9 (cs.getD 20 0#64) j (cs.getD 21 0#64)
        (dgAt cs 4) (dgAt cs 12) (dgAt cs 16)
        (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64))
  | 10, m, i, _, cs, r =>
      marketStep H m (dgAt cs 0) r 10 i 0#64 0#64 (dgAt cs 4) Dg.zero Dg.zero
        (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64))
  | 11, m, _, _, cs, r => PickupAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | _, _, _, _, _, _ => True

theorem inputs12 {cs : List Word} (hv : ∀ i < 12, V (2 + i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧
    V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 ∧
    V 12 = cs.getD 10 0#64 ∧ V 13 = cs.getD 11 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide), hv 9 (by decide), hv 10 (by decide), hv 11 (by decide)⟩

theorem inputs22 {cs : List Word} (hv : ∀ i < 22, V (2 + i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧
    V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 ∧
    V 12 = cs.getD 10 0#64 ∧ V 13 = cs.getD 11 0#64 ∧
    (dwAt 14).v V = dgAt cs 12 ∧ (dwAt 18).v V = dgAt cs 16 ∧
    V 22 = cs.getD 20 0#64 ∧ V 23 = cs.getD 21 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide), hv 9 (by decide), hv 10 (by decide), hv 11 (by decide),
   Dg.ext (hv 12 (by decide)) (hv 13 (by decide)) (hv 14 (by decide)) (hv 15 (by decide)),
   Dg.ext (hv 16 (by decide)) (hv 17 (by decide)) (hv 18 (by decide)) (hv 19 (by decide)),
   hv 20 (by decide), hv 21 (by decide)⟩

theorem margin_close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 3 13 "margin" Margin.close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨x, y, _⟩ := Margin.inputs hv
  simp only [contracts, ← x, ← y]
  exact Margin.close_bwp hs (by decide)

theorem margin_entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 8 8 "certificate" Margin.entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x, y⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e Margin.entry
    (fun r _ _ => Margin.Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x, ← y]
  unfold Margin.entry next lit
  bstep z hz
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_, ⟨_, _, _, _⟩, ha⟩
  bstep _count hc
  bstep capRows hr
  bstep _rows er
  bstep capCols hf
  bstep _cols ef
  bstep capPosted hp
  bstep _posted ep
  bstep _unit eu
  bstep tag ht
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro d _ _ _ ⟨_, ⟨_, _, _, _⟩, hd⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre hpre
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, he⟩
  bstep ptr hptr
  bstep one h1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1, hz] at c
  change Margin.Columns H m ((dwAt 6).v v) (v r.id) true (w64 0) (v z.id) (d.v v)
    (join (v z.id) (v z.id)) (join (v z.id) (v z.id)) at c
  rw [hz, (hd rfl).1] at c
  have start := he rfl
  rw [hpre.1] at start
  simp only [DW.v, hz, ht] at c start
  rw [hz] at hc eu
  rw [hr] at er
  rw [hf] at ef
  rw [hp] at ep
  unfold Margin.Accepted
  rw [← ha]
  exact ⟨start, hc, er, ef, ep, eu, c⟩

theorem margin_column_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 13 "column" Margin.column) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x, y, j, a, b, d, f⟩ := Margin.inputs hv
  show SemBWP m sponge _ v _ true _ e Margin.column (fun r _ _ => Margin.rest H m false i cs (v r.id))
  unfold Margin.rest
  rw [← x, ← y, ← j, ← a, ← b, ← d, ← f]
  unfold Margin.column lit
  dsimp only
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_, ⟨_, _, _, _⟩, ha⟩
  bstep rhs hr
  bstep eq1 he1
  bstep eq2 he2
  bstep cancel hc
  bfrag wideLt_bwp (by wlt) (by wlt) (by wlt) (by wlt) with strict hs
  bstep check hcheck
  bstep _ok ok
  bstep z hz
  bstep three h3
  bstep one h1
  bstep go hg
  bstep col hj
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg, hr, maskOf_getLsbD_zero, h3, h1, hz] at c
  rw [hcheck, hr, maskOf_getLsbD_zero] at ok
  by_cases eq : v 10 = v header.b.id
  · simp only [eq, decide_true, ite_true] at c ok
    change (dwAt 2).v v = (dwAt 6).v v ∧ Margin.funding H m ((dwAt 2).v v) (v r.id) at c
    exact .contradiction (by rw [← ha]; exact eq) (hs.mp ok) c.1 c.2
  · simp only [decide_eq_true_eq, eq, ite_false] at c ok
    rw [hc, he1, he2, BitVec.getLsbD_and, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    change Margin.Columns H m ((dwAt 2).v v) (v r.id) true (w64 0) (v col.id) ((dwAt 6).v v)
      (join (v z.id) (v z.id)) (join (v z.id) (v z.id)) at c
    rw [hz, hj] at c
    exact .cancelled (by rw [← ha]; exact eq) (by rw [ok.1, ok.2]) c

theorem margin_facet_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 13 "facet" Margin.facet) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨xt, yd, j, a, b, d, f⟩ := Margin.inputs hv
  show SemBWP m sponge _ v _ true _ e Margin.facet (fun r _ _ => Margin.rest H m true i cs (v r.id))
  unfold Margin.rest
  rw [← xt, ← yd, ← j, ← a, ← b, ← d, ← f, ← hi]
  unfold Margin.facet lit
  dsimp only
  bstep z hz
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_, ⟨_, _, _, _⟩, ha⟩
  bstep ptrW hpw
  bstep w hw
  bstep x hx
  bstep top htop
  bstep neg hn
  bstep abs_ habs
  bstep mag hm
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro term _ _ _ ⟨_, ⟨_, _⟩, lo, high_⟩
  try dsimp only
  refine (wideMux_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro px _ _ _ ⟨_, ⟨_, _⟩, hpx⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro pos _ _ _ ⟨_, ⟨_, _⟩, pos_⟩
  refine (wideMux_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro nx _ _ _ ⟨_, ⟨_, _⟩, hnx⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro negsum _ _ _ ⟨_, ⟨_, _⟩, neg_⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro dig _ _ _ ⟨_, ⟨_, _, _, _⟩, hd⟩
  bstep k hk
  bstep below hlt
  bstep one h1
  bstep two h2
  bstep go hg
  bstep ptr hptr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro wire h
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg, hlt, maskOf_getLsbD_zero, h1, h2] at c
  have tail : Margin.Columns H m ((dwAt 2).v v) (v r.id) (decide ((v k.id).toNat < (v header.a.id).toNat))
      (v k.id) (v 10) (dig.v v) (readWide v pos) (readWide v negsum) := by
    cases hb : decide ((v k.id).toNat < (v header.a.id).toNat) <;> rw [hb] at c <;> exact c
  have fact : readWide v term = (v mag.id).toNat * (v w.1.id).toNat := by
    unfold readWide; rw [lo, high_, product]
  have zero : readWide v (z, z) = 0 := by simp only [readWide, hz]; rfl
  have hash : dig.v v = H ((dwAt 6).v v) ⟨v 10, v 0, v x.1.id, 0#64⟩ := by
    rw [(hd rfl).1]; simp only [DW.v, hz]; try rfl
  have weight := hw.1
  dsimp only [W.toConsPtr] at weight
  rw [hpw] at weight
  rw [hk, hash, pos_, neg_, hpx, hnx, zero, fact, weight, hm, habs, hz, hn, maskOf_getLsbD_zero, htop] at tail
  apply Margin.Columns.facet (v x.1.id)
  rw [← ha]
  exact tail

private theorem bv_or_eq_zero {a b : Word} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
  · have := congrArg (fun w => w.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
    exact this.1
  · have := congrArg (fun w => w.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
    exact this.2

private theorem bv_xor_eq_zero {a b : Word} (h : (a ^^^ b) = 0#64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have := congrArg (fun w => w.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

private theorem dg_eq_iff_or_xor_zero (x y : Dg) :
    (((x.a ^^^ y.a) ||| (x.b ^^^ y.b)) ||| ((x.c ^^^ y.c) ||| (x.d ^^^ y.d))) = 0#64 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := bv_or_eq_zero h
    obtain ⟨ha, hb⟩ := bv_or_eq_zero hl
    obtain ⟨hc, hd⟩ := bv_or_eq_zero hr
    exact Dg.ext (bv_xor_eq_zero ha) (bv_xor_eq_zero hb) (bv_xor_eq_zero hc) (bv_xor_eq_zero hd)
  · intro h; subst h; simp

theorem eqDW_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (eqDW x y) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧ (V r.id).getLsbD 0 = decide (x.v V = y.v V)) := by
  unfold eqDW lit
  refine (SemBWP.of_semWP (wp_xorW hx.a hy.a)).step ?_
  intro xa _ _ _ ⟨_, _, _, hxa⟩
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.b; omega) (by have := hy.b; omega))).step ?_
  intro xb _ _ _ ⟨_, _, _, hxb⟩
  bstep l hl
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.c; omega) (by have := hy.c; omega))).step ?_
  intro xc _ _ _ ⟨_, _, _, hxc⟩
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.d; omega) (by have := hy.d; omega))).step ?_
  intro xd _ _ _ ⟨_, _, _, hxd⟩
  bstep rr hrr
  bstep lr hlr
  bstep z hz
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).weaken ?_
  intro out _ _ _ ⟨_, hout, _, eout⟩
  refine ⟨by omega, hout, ?_⟩
  rw [eout, maskOf_getLsbD_zero, hlr, hl, hrr, hxa, hxb, hxc, hxd, hz]
  change decide ((((x.v V).a ^^^ (y.v V).a) ||| ((x.v V).b ^^^ (y.v V).b)) |||
                  (((x.v V).c ^^^ (y.v V).c) ||| ((x.v V).d ^^^ (y.v V).d)) = 0#64) = decide (x.v V = y.v V)
  by_cases heq : x.v V = y.v V
  · rw [decide_eq_true heq, decide_eq_true ((dg_eq_iff_or_xor_zero _ _).mpr heq)]
  · rw [decide_eq_false heq, decide_eq_false (fun hc => heq ((dg_eq_iff_or_xor_zero _ _).mp hc))]

theorem pay_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 10 12 "pay" pay) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨ht, hsc, ha0, ha1, hd0, hd1⟩ := inputs12 hv
  show SemBWP m sponge _ v _ true _ e pay (fun r _ _ =>
    marketStep H m (dgAt cs 0) (v r.id) 10 i 0#64 0#64 (dgAt cs 4) Dg.zero Dg.zero
      (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64)))
  rw [← ht, ← hsc, ← ha0, ← ha1, ← hd0, ← hd1, ← hi]
  unfold pay lit
  dsimp only
  bstep z hz
  gread 8 sys hsys
  bfrag hashD_bwp hs (by dlt) (by dlt) with hcomb hcomb_
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hterms⟩
  gread 10 a10 ha10
  bfrag wideLt_bwp (by vlt) (by vlt) (by vlt) (by vlt) with def_ hdef
  refine (wideMux_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro top _ _ _ ⟨_, ⟨_, _⟩, htop⟩
  refine (wideSub_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro amt _ _ _ ⟨_, ⟨_, _⟩, hamt⟩
  bstep _hi0 hhi0
  gle hcov
  bstep rem hrem
  gread 14 claim hclaim
  gread 16 ref href
  gread 18 plan hplan
  bstep k1 hk1
  bstep isOne hisOne
  bstep both hboth
  bfrag eqDW_bwp (by dlt) (by dlt) with sameOwn hsameOwn
  bstep coalesced hcoal
  bstep notSame hnotSame
  bstep diffOne hdiffOne
  gread 56 r56_0 hr56_0
  bfrag eqDW_bwp (by dlt) (by dlt) with takeC htakeC
  bstep claimOnly hclaimOnly
  bstep notTakeC hnotTakeC
  bstep refundOnly hrefundOnly
  gread 56 r56 hr56
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro exp56 _ _ _ ⟨_, ⟨_, _, _, _⟩, hexp56⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, h56⟩
  bstep bothOrC hbothOrC
  bstep coalOrR hcoalOrR
  bstep pay58 hpay58
  gread 58 r58 hr58
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, h58⟩
  gread 60 r60 hr60
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro m60 _ _ _ ⟨_, ⟨_, _, _, _⟩, hm60⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, h60⟩
  gread 62 r62 hr62
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro m62 _ _ _ ⟨_, ⟨_, _, _, _⟩, hm62⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, h62⟩
  bstep bothOrCoal hbothOrCoal
  bstep uniAmt huniAmt
  bstep outAmt houtAmt
  bstep leftAmt hleftAmt
  bstep done hdone
  bstep k2 hk2
  bfrag hashD_bwp hs (by dlt) (by dlt) with closed hclosed
  bstep k1_ hk1_
  bstep tagBit htagBit
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro other _ _ _ ⟨_, ⟨_, _, _, _⟩, hother⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with p1 hp1
  bfrag hashD_bwp hs (by dlt) (by dlt) with partial_ hpartial
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro post _ _ _ ⟨_, ⟨_, _, _, _⟩, hpost⟩
  gread 22 post22 hpost22
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpostEq⟩
  bstep negOut hnegOut
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  intro _ _
  have hterms' : (dwAt 2).v v = H (recAt m (w64 8)) ((dwAt 6).v v) := by
    have := hterms rfl; rw [hcomb_.1, hsys] at this; exact this
  have hamt_nat : join (v amt.1.id) (v amt.2.id) = (v amt.1.id).toNat := by
    unfold join; rw [hhi0, hz]; simp [w64]
  have howed_eq : (v amt.1.id).toNat =
      if join (v 10) (v 11) < join (v 12) (v 13) then join (v 12) (v 13) - join (v 10) (v 11) else 0 := by
    have hsub := hamt
    unfold readWide at hsub htop hdef
    dsimp only at hsub htop hdef
    rw [hamt_nat, htop] at hsub
    by_cases hlt : join (v 10) (v 11) < join (v 12) (v 13)
    · have hd : (v def_.id).getLsbD 0 = true := hdef.mpr hlt
      rw [hd, ite_eq_left rfl] at hsub
      rw [ite_eq_left hlt]; omega
    · have hd : (v def_.id).getLsbD 0 = false := by
        cases h : (v def_.id).getLsbD 0
        · rfl
        · exact absurd (hdef.mp h) hlt
      rw [hd] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      rw [ite_eq_right hlt]; omega
  have hwa : w64 (v amt.1.id).toNat = v amt.1.id := by
    apply BitVec.eq_of_toNat_eq; simp [w64]
  have hposted : v a10.a.id = (recAt m (w64 10)).a := congrArg Dg.a ha10
  have hplanc : v plan.c.id = (recAt m (w64 18)).c := congrArg Dg.c hplan
  have hisOne' : (v isOne.id).getLsbD 0 = decide ((recAt m (w64 18)).c = 1#64) := by
    rw [hisOne, maskOf_getLsbD_zero, hk1, hplanc]; rfl
  have hboth' : (v both.id).getLsbD 0 = ! decide ((recAt m (w64 18)).c = 1#64) := by
    rw [hboth, BitVec.getLsbD_not, hisOne']; simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and]
  have hsame' : (v sameOwn.id).getLsbD 0 = decide (recAt m (w64 14) = recAt m (w64 16)) := by
    rw [hsameOwn, hclaim, href]
  have htake' : (v takeC.id).getLsbD 0 = decide (recAt m (w64 56) = recAt m (w64 14)) := by
    rw [htakeC, hr56_0, hclaim]
  have hcoal' : (v coalesced.id).getLsbD 0 =
      (decide ((recAt m (w64 18)).c = 1#64) && decide (recAt m (w64 14) = recAt m (w64 16))) := by
    rw [hcoal, BitVec.getLsbD_and, hisOne', hsame']
  have hdiff' : (v diffOne.id).getLsbD 0 =
      (decide ((recAt m (w64 18)).c = 1#64) && ! decide (recAt m (w64 14) = recAt m (w64 16))) := by
    rw [hdiffOne, BitVec.getLsbD_and, hisOne', hnotSame, BitVec.getLsbD_not, hsame']
    simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and]
  have hco' : (v claimOnly.id).getLsbD 0 =
      ((decide ((recAt m (w64 18)).c = 1#64) && ! decide (recAt m (w64 14) = recAt m (w64 16))) &&
       decide (recAt m (w64 56) = recAt m (w64 14))) := by
    rw [hclaimOnly, BitVec.getLsbD_and, hdiff', htake']
  have hro' : (v refundOnly.id).getLsbD 0 =
      ((decide ((recAt m (w64 18)).c = 1#64) && ! decide (recAt m (w64 14) = recAt m (w64 16))) &&
       ! decide (recAt m (w64 56) = recAt m (w64 14))) := by
    rw [hrefundOnly, BitVec.getLsbD_and, hdiff', hnotTakeC, BitVec.getLsbD_not, htake']
    simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and]
  have hrem_eq : v rem.id = (recAt m (w64 10)).a - w64 (v amt.1.id).toNat := by
    rw [hrem, hposted, hwa]
  have hout_eq : v outAmt.id =
      if ¬ ((recAt m (w64 18)).c = 1#64) ∨ recAt m (w64 14) = recAt m (w64 16) then (recAt m (w64 10)).a
      else if (recAt m (w64 18)).c = 1#64 ∧ recAt m (w64 14) ≠ recAt m (w64 16) ∧ recAt m (w64 56) = recAt m (w64 14)
           then w64 (v amt.1.id).toNat
           else (recAt m (w64 10)).a - w64 (v amt.1.id).toNat := by
    rw [houtAmt, hbothOrCoal, BitVec.getLsbD_or, hboth', hcoal', hposted, huniAmt, hco', hrem_eq, hwa]
    by_cases h1 : (recAt m (w64 18)).c = 1#64 <;>
    by_cases h2 : recAt m (w64 14) = recAt m (w64 16) <;>
    by_cases h3 : recAt m (w64 56) = recAt m (w64 14) <;>
    simp [h1, h2, h3]
  have hleft_eq : v leftAmt.id = (recAt m (w64 10)).a - v outAmt.id := by
    rw [hleftAmt, hposted]
  have hpost_val : post.v v =
      let leftA := (recAt m (w64 10)).a - v outAmt.id
      let cl := H ((dwAt 2).v v) ⟨(recAt m (w64 10)).a, 2#64, 0#64, 0#64⟩
      let pt := H (H ((dwAt 2).v v) ⟨(recAt m (w64 10)).a, 2#64,
        if (recAt m (w64 18)).c = 1#64 ∧ recAt m (w64 14) ≠ recAt m (w64 16) ∧ recAt m (w64 56) = recAt m (w64 14)
        then 1#64 else 2#64, leftA⟩)
        (if (recAt m (w64 18)).c = 1#64 ∧ recAt m (w64 14) ≠ recAt m (w64 16) ∧ recAt m (w64 56) = recAt m (w64 14)
        then recAt m (w64 16) else recAt m (w64 14))
      if leftA = 0#64 then cl else pt := by
    rw [hpost, hdone, maskOf_getLsbD_zero, hleft_eq, hz, hclosed.1, hpartial.1, hp1.1, hother, href, hclaim]
    dsimp only [DW.v]
    rw [hposted, hz, htagBit, hk2, hk1_, hco', hleft_eq]
    by_cases h1 : (recAt m (w64 18)).c = 1#64 <;>
    by_cases h2 : recAt m (w64 14) = recAt m (w64 16) <;>
    by_cases h3 : recAt m (w64 56) = recAt m (w64 14) <;>
    simp [h1, h2, h3, show w64 0 = 0#64 from rfl, show w64 1 = 1#64 from rfl, show w64 2 = 2#64 from rfl]
  refine Walk.pay hterms' (v amt.1.id).toNat howed_eq (by rw [← hposted]; exact hcov) ?_
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h56 rfl
    rw [hr56, hexp56, hro', href, hclaim] at this
    by_cases h1 : (recAt m (w64 18)).c = 1#64 <;>
    by_cases h2 : recAt m (w64 14) = recAt m (w64 16) <;>
    by_cases h3 : recAt m (w64 56) = recAt m (w64 14) <;>
    simp [h1, h2, h3] at this ⊢ <;> exact this
  · have := h58 rfl
    rw [hr58] at this
    dsimp only [DW.v] at this
    rw [hpay58, hbothOrC, BitVec.getLsbD_or, hboth', hco', hcoalOrR, hcoal', hposted, hrem_eq, hz, hwa] at this
    by_cases h1 : (recAt m (w64 18)).c = 1#64 <;>
    by_cases h2 : recAt m (w64 14) = recAt m (w64 16) <;>
    by_cases h3 : recAt m (w64 56) = recAt m (w64 14) <;>
    simp [h1, h2, h3, hwa, show w64 0 = 0#64 from rfl] at this ⊢ <;> exact this
  · intro hnot1
    have hbT : (v both.id).getLsbD 0 = true := by rw [hboth']; simp [hnot1]
    constructor
    · have := h60 rfl; rw [hm60, hbT, ite_eq_left rfl, hr60, href] at this; exact this
    · have := h62 rfl; rw [hm62, hbT, ite_eq_left rfl, hr62] at this
      dsimp only [DW.v] at this; rw [hrem_eq, hz] at this
      simpa only [show w64 0 = 0#64 from rfl] using this
  · have := hpostEq rfl
    rw [hpost22, hpost_val, hout_eq] at this
    exact this
  · rw [hpost_val, hnegOut, hz, hout_eq] at hpaid
    simpa only [show w64 0 = 0#64 from rfl] using hpaid

theorem doneMarket_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 9 22 "done_market" doneMarket) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m j _ cs _ v e hj _ hv
  obtain ⟨ht, hsc, ha0, ha1, hd0, hd1, hexp, hpr, hi_, hk_⟩ := inputs22 hv
  show SemBWP m sponge _ v _ true _ e doneMarket (fun r _ _ =>
    marketStep H m (dgAt cs 0) (v r.id) 9 (cs.getD 20 0#64) j (cs.getD 21 0#64)
      (dgAt cs 4) (dgAt cs 12) (dgAt cs 16)
      (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64)))
  rw [← ht, ← hsc, ← ha0, ← ha1, ← hd0, ← hd1, ← hexp, ← hpr, ← hi_, ← hk_, ← hj]
  unfold doneMarket lit
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hmatch⟩
  bstep k hk
  gread 18 p18 hp18
  bstep lt hlt
  bstep k6 h6
  bstep k10 h10
  bstep id hid
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩ hbmax _
  have c := call rfl rfl
  dsimp only at c
  rw [hid, hlt, maskOf_getLsbD_zero, h6, h10] at c
  have hpb : v p18.b.id = (recAt m (w64 18)).b := congrArg Dg.b hp18
  refine Walk.doneMarket (hmatch rfl) ?_
  by_cases hmore : (v k.id).toNat < (recAt m (w64 18)).b.toNat
  · have hmore' : decide ((v k.id).toNat < (v p18.b.id).toNat) = true := decide_eq_true (by rw [hpb]; exact hmore)
    rw [hmore', ite_eq_left rfl] at c
    change marketStep H m ((dwAt 2).v v) (v r.id) 6 (v k.id) 0#64 0#64 ((dwAt 6).v v) Dg.zero Dg.zero
      (join (v 10) (v 11)) (join (v 12) (v 13)) at c
    have w := c hbmax (fun _ => hmore)
    rw [hk] at w hmore
    dsimp only
    rw [ite_eq_left hmore]
    exact w
  · have hmore' : decide ((v k.id).toNat < (v p18.b.id).toNat) = false := decide_eq_false (by rw [hpb]; exact hmore)
    rw [hmore', ite_eq_right (by decide)] at c
    change marketStep H m ((dwAt 2).v v) (v r.id) 10 (v k.id) 0#64 0#64 ((dwAt 6).v v) Dg.zero Dg.zero
      (join (v 10) (v 11)) (join (v 12) (v 13)) at c
    have w := c hbmax (by intro h; cases h)
    rw [hk] at w hmore
    dsimp only
    rw [ite_eq_right hmore]
    exact w

theorem item_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 7 22 "item" item) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m j _ cs _ v e hj _ hv
  obtain ⟨ht, hsc, ha0, ha1, hd0, hd1, hexp, hpr, hi_, hk_⟩ := inputs22 hv
  show SemBWP m sponge _ v _ true _ e item (fun r _ _ =>
    marketStep H m (dgAt cs 0) (v r.id) 7 (cs.getD 20 0#64) j (cs.getD 21 0#64)
      (dgAt cs 4) (dgAt cs 12) (dgAt cs 16)
      (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64)))
  rw [← ht, ← hsc, ← ha0, ← ha1, ← hd0, ← hd1, ← hexp, ← hpr, ← hi_, ← hk_, ← hj]
  unfold item lit
  dsimp only
  bstep z hz
  bstep x hx
  bstep top htop
  bstep neg hneg
  bstep abs_ habs
  bstep mag hmag
  refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
  intro term _ _ _ ⟨_, ⟨_, _⟩, tlo, thi⟩
  try dsimp only
  refine (wideMux_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro pterm _ _ _ ⟨_, ⟨_, _⟩, hpterm⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro pos _ _ _ ⟨_, ⟨_, _⟩, hpos⟩
  refine (wideMux_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro dterm _ _ _ ⟨_, ⟨_, _⟩, hdterm⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro debt _ _ _ ⟨_, ⟨_, _⟩, hdebt⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro scope' _ _ _ ⟨_, ⟨_, _, _, _⟩, hscope'⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro prices' _ _ _ ⟨_, ⟨_, _, _, _⟩, hprices'⟩
  bstep k hk
  bstep lt hlt
  bstep k7 h7
  bstep k9 h9
  bstep id hid
  bstep ptr' hptr'
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩ hbmax _
  have c := call rfl rfl
  dsimp only at c
  rw [hid, hlt, maskOf_getLsbD_zero, h7, h9] at c
  have hfact : readWide v term = (v mag.id).toNat * (v x.2.id).toNat := by
    unfold readWide; rw [tlo, thi, product]
  have hzero : readWide v (z, z) = 0 := by simp only [readWide, hz]; rfl
  have hsc_eq : scope'.v v = H ((dwAt 6).v v) ⟨v 0, v x.1.id, 0#64, 0#64⟩ := by
    rw [(hscope' rfl).1]; simp only [DW.v, hz]; rfl
  have hpr_eq : prices'.v v = H ((dwAt 18).v v) ⟨v 0, v x.2.id, 0#64, 0#64⟩ := by
    rw [(hprices' rfl).1]; simp only [DW.v, hz]; rfl
  refine Walk.item (v x.1.id) (v x.2.id) ?_
  by_cases hmore : (v k.id).toNat < (v 23).toNat
  · have hmore' : decide ((v k.id).toNat < (v 23).toNat) = true := decide_eq_true hmore
    rw [hmore', ite_eq_left rfl] at c
    change marketStep H m ((dwAt 2).v v) (v r.id) 7 (v 22) (v k.id) (v 23) (scope'.v v) ((dwAt 14).v v) (prices'.v v)
      (readWide v pos) (readWide v debt) at c
    have w := c hbmax (by intro h; cases h)
    rw [hk] at w hmore
    rw [hpos, hdebt, hpterm, hdterm, hzero, hfact, hmag, habs, hz, hneg,
      maskOf_getLsbD_zero, htop, hsc_eq, hpr_eq] at w
    dsimp only
    rw [ite_eq_left hmore]
    simpa only [readWide, show (63 : UInt8).toNat = 63 from rfl, show w64 0 = 0#64 from rfl] using w
  · have hmore' : decide ((v k.id).toNat < (v 23).toNat) = false := decide_eq_false hmore
    rw [hmore', ite_eq_right (by decide)] at c
    change marketStep H m ((dwAt 2).v v) (v r.id) 9 (v 22) (v k.id) (v 23) (scope'.v v) ((dwAt 14).v v) (prices'.v v)
      (readWide v pos) (readWide v debt) at c
    have w := c hbmax (by intro h; cases h)
    rw [hk] at w hmore
    rw [hpos, hdebt, hpterm, hdterm, hzero, hfact, hmag, habs, hz, hneg,
      maskOf_getLsbD_zero, htop, hsc_eq, hpr_eq] at w
    dsimp only
    rw [ite_eq_right hmore]
    simpa only [readWide, show (63 : UInt8).toNat = 63 from rfl, show w64 0 = 0#64 from rfl] using w

theorem market_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 6 12 "market" market) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨ht, hsc, ha0, ha1, hd0, hd1⟩ := inputs12 hv
  show SemBWP m sponge _ v _ true _ e market (fun r _ _ =>
    marketStep H m (dgAt cs 0) (v r.id) 6 i 0#64 0#64 (dgAt cs 4) Dg.zero Dg.zero
      (join (cs.getD 8 0#64) (cs.getD 9 0#64)) (join (cs.getD 10 0#64) (cs.getD 11 0#64)))
  rw [← ht, ← hsc, ← ha0, ← ha1, ← hd0, ← hd1, ← hi]
  unfold market next lit
  dsimp only
  bstep z hz
  refine (MarginPlan.marketPtr_bwp (by vlt)).step ?_
  intro pos _ _ _ ⟨_, _, hpos⟩
  refine (readD_bwp (by vlt)).step ?_
  intro key _ _ _ ⟨_, ⟨_, _, _, _⟩, hkey⟩
  bstep pos2 hpos2
  refine (readD_bwp (by vlt)).step ?_
  intro prices _ _ _ ⟨_, ⟨_, _, _, _⟩, hprices⟩
  bstep kpair hkpair
  bstep c2 hc2
  gle hkmin
  bstep c64 hc64
  gle hkmax
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro scope' _ _ _ ⟨_, ⟨_, _, _, _⟩, hscope'⟩
  bstep ptr' hptr'
  bstep k7 h7
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩ hbmax hlt
  have c := call rfl rfl
  dsimp only at c
  rw [h7] at c
  change marketStep H m ((dwAt 2).v v) (v r.id) 7 (v 0) (v z.id) (v kpair.1.id) (scope'.v v) (prices.v v)
    ⟨v z.id, v z.id, v z.id, v z.id⟩ (join (v 10) (v 11)) (join (v 12) (v 13)) at c
  have w := c hbmax (by intro h; cases h)
  have hi8 : (v 0).toNat < 8 := Nat.lt_of_lt_of_le (hlt rfl) hbmax
  have hpos_eq : v pos.id = w64 (24 + 4 * (v 0).toNat) := by
    rw [hpos]; exact MarginPlan.marketPtr_eq _ hi8
  have hkey_eq : key.v v = recAt m (w64 (24 + 4 * (v 0).toNat)) := by
    rw [hkey rfl, hpos_eq]
  have hprices_eq : prices.v v = recAt m (w64 (24 + 4 * (v 0).toNat) + 2#64) := by
    rw [hprices rfl, hpos2, hpos_eq]
  have hsc_eq : scope'.v v = H (H ((dwAt 6).v v) (recAt m (w64 (24 + 4 * (v 0).toNat))))
      ⟨v kpair.1.id, 0#64, 0#64, 0#64⟩ := by
    rw [(hscope' rfl).1]
    simp only [List.map_cons, List.map_nil, chainFrom, List.foldl_cons, List.foldl_nil, hkey_eq]
    dsimp only [DW.v]
    rw [hz]; rfl
  rw [hc2] at hkmin
  rw [hc64] at hkmax
  refine Walk.market (v kpair.1.id) ⟨hkmin, hkmax⟩ ?_
  rw [hz, hsc_eq, hprices_eq] at w
  exact w

theorem release_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 5 8 "release" release) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre_in, hterms_in⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e release (fun r _ _ =>
    ReleaseAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre_in, ← hterms_in]
  unfold release next lit
  bstep z hz
  bstep one hone
  refine (MarginPlan.check_bwp hs).step ?_
  intro plan _ _ _ ⟨_, ⟨_, _, _, _⟩, hplan⟩
  gread 2 place hplace
  bstep _n1 hn1
  bstep _pd hpd
  gread 20 esc hesc
  refine MarginPlan.home_bwp.step ?_
  intro hm _ _ _ ⟨_, ⟨_, _, _, _⟩, hhm⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hsame_esc⟩
  gread 10 a10 ha10
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hsmall⟩
  gle hprompt
  bfrag hashD_bwp hs (by dlt) (by dlt) with funded hfunded
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpre_funded⟩
  bstep stag hstag
  gread 12 r12 hr12
  gread 14 r14 hr14
  gread 16 r16 hr16
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro scope0 _ _ _ ⟨_, ⟨_, _, _, _⟩, hscope0⟩
  bstep p64 hp64
  bstep k6 h6
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h6] at c
  change marketStep H m ((dwAt 6).v v) (v r.id) 6 (v z.id) 0#64 0#64 (scope0.v v) Dg.zero Dg.zero
    (join (v z.id) (v z.id)) (join (v z.id) (v z.id)) at c
  have hplan_eq : plan.v v = recAt m (w64 18) := hplan.1
  have hplan' : MarginPlan.PlanValid H m (recAt m (w64 18)) := hplan_eq ▸ hplan
  have w := c hplan'.2.2.2.1 (fun _ => by rw [hz]; exact hplan'.2.2.1)
  have hnonce : (recAt m (w64 2)).a = 1#64 := by
    have := congrArg Dg.a hplace; dsimp only [DW.v] at this; rw [← this, hn1, hone]; rfl
  have hpland : (recAt m (w64 18)).d = 1#64 := by
    have := congrArg Dg.d hplan_eq; dsimp only [DW.v] at this; rw [← this, hpd, hn1, hone]; rfl
  have hesc_eq : recAt m (w64 20) = MarginPlan.homeOf m := by
    have := hsame_esc rfl; rw [hesc, hhm] at this; exact this
  have ha_a : v a10.a.id = (recAt m (w64 10)).a := congrArg Dg.a ha10
  have ha_b : v a10.b.id = (recAt m (w64 10)).b := congrArg Dg.b ha10
  have hsmall' : (recAt m (w64 10)).a.toNat < lim := by
    rw [← ha_a]; exact hsmall rfl
  have hprompt' : (recAt m (w64 10)).b.toNat ≤ 1 := by
    rw [← ha_b]; rw [hone] at hprompt; exact hprompt
  have hpre_eq : (dwAt 2).v v = H ((dwAt 6).v v) ⟨(recAt m (w64 10)).a, 1#64, 0#64, 0#64⟩ := by
    have := hpre_funded rfl; rw [hfunded.1] at this
    dsimp only [DW.v] at this
    rw [ha_a, hone, hz] at this
    exact this
  have hsc0_eq : scope0.v v =
      chainFrom H ⟨w64 0x4d5247504f533031, (recAt m (w64 18)).b, (recAt m (w64 10)).a, (recAt m (w64 10)).b⟩
        [recAt m (w64 12), recAt m (w64 14), recAt m (w64 16)] := by
    rw [(hscope0 rfl).1]
    simp only [List.map_cons, List.map_nil, hr12, hr14, hr16]
    have hpb : v plan.b.id = (recAt m (w64 18)).b := congrArg Dg.b hplan_eq
    dsimp only [DW.v]
    rw [hstag, hpb, ha_a, ha_b]
  refine ⟨hplan', hnonce, hpland, hesc_eq, hsmall', hprompt', hpre_eq, ?_⟩
  have hz0 : join (v z.id) (v z.id) = 0 := by rw [hz]; rfl
  rw [hz0, hz, hsc0_eq] at w
  exact w

private theorem callCert_bwp {z : U} {sysBefore sys : DW}
    (hz : z.id < n) (hb : sysBefore.Lt n) (hs : sys.Lt n) :
    SemBWP mem sponge (ContractCallOk (contracts H) mem) V g true n es
      (next 8 z z (sysBefore.wires ++ sys.wires))
      (fun certRet n' _ => n ≤ n' ∧ certRet.id < n' ∧
        Margin.Accepted H mem (sysBefore.v V) (sys.v V) (V certRet.id)) := by
  unfold next lit
  bstep k8 h8
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb1 := hb.a; have hb2 := hb.b; have hb3 := hb.c; have hb4 := hb.d
    have hs1 := hs.a; have hs2 := hs.b; have hs3 := hs.c; have hs4 := hs.d
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro certRet _ _ _ ⟨_, hcr, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h8] at c
  change Margin.Accepted H mem (sysBefore.v V) (sys.v V) (V certRet.id) at c
  exact ⟨by omega, hcr, c⟩

theorem fund_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 4 8 "fund" fund) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ p cs _ v e _ hp hv
  obtain ⟨hpre_in, hterms_in⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e fund (fun r _ _ =>
    p = (m (w64 7)).2 → FundAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre_in, ← hterms_in, ← hp]
  unfold fund lit
  dsimp only
  bstep z hz
  gread 8 hdr hhdr
  refine (readD_bwp (by vlt)).step ?_
  intro sys _ _ _ ⟨_, ⟨_, _, _, _⟩, hsys⟩
  bstep p2 hp2
  refine (readD_bwp (by vlt)).step ?_
  intro pos _ _ _ ⟨_, ⟨_, _, _, _⟩, hpos⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with comb hcomb
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hterms⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with init hinit
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpre⟩
  gread 2 place hplace
  bstep _n0 hn0
  bfrag hashD_bwp hs (by dlt) (by dlt) with sysBefore hsysBefore
  refine (callCert_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro certRet _ _ _ ⟨_, _, c⟩
  bstep one hone
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hpost
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid hp_eq
  have hsys_eq : sys.v v = recAt m (m (w64 7)).2 := by rw [hsys rfl, hp_eq]
  have hpos_eq : pos.v v = recAt m ((m (w64 7)).2 + 2#64) := by rw [hpos rfl, hp2, hp_eq]
  have hterms_eq : (dwAt 6).v v = H (recAt m (m (w64 7)).2) (recAt m ((m (w64 7)).2 + 2#64)) := by
    have := hterms rfl; rw [hcomb.1, hsys_eq, hpos_eq] at this; exact this
  have hpre_eq : (dwAt 2).v v = H ((dwAt 6).v v) Dg.zero := by
    have := hpre rfl; rw [hinit.1] at this
    dsimp only [DW.v] at this
    rw [hz] at this; exact this
  have hnonce : (recAt m (w64 2)).a = 0#64 := by
    have := congrArg Dg.a hplace; dsimp only [DW.v] at this; rw [← this, hn0, hz]; rfl
  have hcert : Margin.Accepted H m (H (recAt m (m (w64 7)).2) Dg.zero) (recAt m (m (w64 7)).2) (v certRet.id) := by
    rw [hsysBefore.1, hsys_eq] at c
    dsimp only [DW.v] at c
    rw [hz] at c; exact c
  have hha : v hdr.a.id = (recAt m (w64 8)).a := congrArg Dg.a hhdr
  have hhc : v hdr.c.id = (recAt m (w64 8)).c := congrArg Dg.c hhdr
  refine ⟨hterms_eq, hpre_eq, hnonce, ⟨v certRet.id, hcert⟩, ?_⟩
  rw [hpost.1] at hpaid
  dsimp only [DW.v] at hpaid
  rw [hha, hhc, hone, hz] at hpaid
  exact hpaid

private theorem distinct_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (PartitionFeed.distinct x y) (fun _ n' _ =>
      n ≤ n' ∧ x.v V ≠ y.v V) := by
  unfold PartitionFeed.distinct
  refine (SemBWP.of_semWP (wp_xorW hx.a hy.a)).step ?_
  intro xa _ _ _ ⟨_, _, _, hxa⟩
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.b; omega) (by have := hy.b; omega))).step ?_
  intro xb _ _ _ ⟨_, _, _, hxb⟩
  bstep l hl
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.c; omega) (by have := hy.c; omega))).step ?_
  intro xc _ _ _ ⟨_, _, _, hxc⟩
  refine (SemBWP.of_semWP (wp_xorW (by have := hx.d; omega) (by have := hy.d; omega))).step ?_
  intro xd _ _ _ ⟨_, _, _, hxd⟩
  bstep rr hrr
  bstep lr hlr
  bstep nz hnz
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  refine ⟨by omega, ?_⟩
  have h1 := hreq rfl
  rw [hnz, maskOf_getLsbD_zero, decide_eq_true_eq, hlr, hl, hrr, hxa, hxb, hxc, hxd] at h1
  exact MarginPlan.dg_ne_of_or_xor_ne_zero h1

private theorem notRights_bwp (hs : IsComp H Q sponge) {x : DW} (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g true n es (PartitionFeed.notRights x) (fun _ n' _ =>
      n ≤ n' ∧ x.v V ≠ Dealer.reserved H) := by
  unfold PartitionFeed.notRights lit
  bstep z hz
  bstep k28 hk28
  bstep tp htp
  bfrag chainM_bwp hs _ (by dlt) (by dall) with rg hrg
  refine (distinct_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hne⟩
  refine ⟨by omega, ?_⟩
  rw [hrg.1] at hne
  simpa only [Dealer.reserved, List.map_cons, List.map_nil, DW.v, hz, hk28, htp,
    Dg.zero, show w64 28 = 28#64 from rfl, show w64 0 = 0#64 from rfl] using hne

theorem pickup_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 11 8 "pickup" pickup) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre_in, hterms_in⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e pickup (fun r _ _ =>
    PickupAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre_in, ← hterms_in]
  unfold pickup lit
  bstep z hz
  bstep one hone
  bstep two htwo
  gread 2 place hplace
  bstep _n2 hn2
  gread 10 a ha
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, haaSmall⟩
  gle habMin
  gle habMax
  bstep _acPos hacPos
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hacSmall⟩
  gle hacLe
  gread 12 rcpt hrcpt
  refine (notRights_bwp hs (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnr⟩
  refine MarginPlan.home_bwp.step ?_
  intro hm _ _ _ ⟨_, ⟨_, _, _, _⟩, hhm⟩
  refine (distinct_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hdist⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre1 hpre1
  bfrag hashD_bwp hs (by dlt) (by dlt) with expPre hexpPre
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreSame⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with closed hclosed
  bstep mtag hmtag
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt hsalt
  gread 0 actual hactual
  bfrag hashD_bwp hs (by dlt) (by dlt) with hs0 hhs0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx htx
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htxSame⟩
  bstep negAc hnegAc
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  have haa : v a.a.id = (recAt m (w64 10)).a := congrArg Dg.a ha
  have hab : v a.b.id = (recAt m (w64 10)).b := congrArg Dg.b ha
  have hac : v a.c.id = (recAt m (w64 10)).c := congrArg Dg.c ha
  have hcl_eq : closed.v v = H ((dwAt 6).v v) ⟨(recAt m (w64 10)).a, 2#64, 0#64, 0#64⟩ := by
    rw [hclosed.1]; simp only [DW.v, haa, htwo, hz, show w64 2 = 2#64 from rfl, show w64 0 = 0#64 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Dg.a hplace; dsimp only [DW.v] at this; rw [← this, hn2, htwo]; rfl
  · rw [← haa]; exact haaSmall rfl
  · rw [← hab]; rw [hone] at habMin; exact habMin
  · rw [← hab]; rw [htwo] at habMax; exact habMax
  · rw [← hac]; rw [hz] at hacPos; exact hacPos
  · rw [← hac]; exact hacSmall rfl
  · rw [← hac, ← haa]; exact hacLe
  · rw [hrcpt] at hnr; exact hnr
  · rw [hhm, hrcpt] at hdist; exact hdist
  · have := hpreSame rfl; rw [hexpPre.1, hpre1.1, hrcpt] at this
    simpa only [DW.v, haa, htwo, hab, hac, show w64 2 = 2#64 from rfl] using this
  · have h := htxSame rfl
    rw [hactual, htx.1] at h
    simp only [List.map_cons, List.map_nil] at h
    rw [hhs0.1, hsalt.1] at h
    simp only [List.map_cons, List.map_nil, hhm, hcl_eq, hrcpt] at h
    simpa only [DW.v, hmtag, hz, hone, htwo, hac, Dg.zero,
      show w64 0 = 0#64 from rfl, show w64 1 = 1#64 from rfl, show w64 2 = 2#64 from rfl] using h
  · rw [hcl_eq, hnegAc, hz, hac] at hpaid
    simpa only [show w64 0 = 0#64 from rfl] using hpaid

theorem entry_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre_in, hterms_in⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ =>
    Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre_in, ← hterms_in]
  unfold entry lit
  bstep c7 hc7
  bstep act hact
  bstep c2 hc2
  gle hle
  bstep z hz
  bstep k1 hk1
  bstep isRel hisRel
  bstep k2 hk2
  bstep isPick hisPick
  bstep r5 hr5
  bstep r11 hr11
  bstep r4 hr4
  bstep id1 hid1
  bstep id hid
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hid, hid1, hisRel, hisPick, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hk1, hk2, hr5, hr11, hr4] at c
  have hact1 : v act.1.id = (m (w64 7)).1 := by
    have := hact.1; dsimp only [W.toConsPtr] at this; rw [hc7] at this; exact this
  have hact2 : v act.2.id = (m (w64 7)).2 := by
    have := hact.2; dsimp only [W.toConsPtr] at this; rw [hc7] at this; exact this
  rw [hc2] at hle
  by_cases h1 : v act.1.id = 1#64
  · rw [ite_eq_left (by simp [h1, show w64 1 = 1#64 from rfl])] at c
    exact Or.inr (Or.inl ⟨by rw [← hact1]; exact h1, c⟩)
  · rw [ite_eq_right (by simp [h1, show w64 1 = 1#64 from rfl])] at c
    by_cases h2 : v act.1.id = 2#64
    · rw [ite_eq_left (by simp [h2, show w64 2 = 2#64 from rfl])] at c
      exact Or.inr (Or.inr ⟨by rw [← hact1]; exact h2, c⟩)
    · rw [ite_eq_right (by simp [h2, show w64 2 = 2#64 from rfl])] at c
      have h0 : v act.1.id = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hn1 : (v act.1.id).toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
        have hn2 : (v act.1.id).toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
        have : (v act.1.id).toNat ≤ 2 := hle
        change (v act.1.id).toNat = 0; omega
      exact Or.inl ⟨by rw [← hact1]; exact h0, c hact2⟩

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book, program, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry_region H
    · exact margin_facet_region hs
    · exact margin_column_region H
    · exact margin_close_region hs
    · exact fund_region hs
    · exact release_region hs
    · exact market_region hs
    · exact item_region hs
    · exact margin_entry_region hs
    · exact doneMarket_region H
    · exact pay_region hs
    · exact pickup_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms entry_region margin_facet_region margin_column_region margin_close_region
  fund_region release_region market_region item_region margin_entry_region doneMarket_region
  pay_region pickup_region sound

end MarginVault

end PanZk.Zkvm.GeneralVenueBook
