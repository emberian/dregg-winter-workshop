-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionRightsBook
import PanZk.Zkvm.MarginPlanSound

/-! Whole-book `SemBookWP` soundness for `PartitionRightsBook.book` covering
bearer mint/merge/redeem/expire (regions `6, 1, 2, 3, 4`, ending with the
reserved `RIGHTS` account) and read-only settled `MarginPlan.observe`
(region `5`, excluding `RIGHTS` from the final slot). -/

namespace PanZk.Zkvm.GeneralVenueBook.Partition

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW)
open Margin (join readWide product)

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

local macro "ble" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_leW (by vlt) (by vlt))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "bxor" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

/-- Cell-pair suffix after `(home, holder)`, terminating with `Dealer.reserved H` (`RIGHTS`). -/
inductive CellSuffix (H : Comp) (m : Heap) (post : Dg) (sets cash r : Word) :
    Nat → Word → Dg → Prop
  | close {tx : Dg}
      (endsRights : H tx (Dealer.reserved H) = recAt m (w64 0))
      (paid : Paid m r post sets cash 0#64) :
      CellSuffix H m post sets cash r 4 0#64 tx
  | step {count : Word} {tx : Dg} (cellA cellB : Dg)
      (later :
        let more := count - 1#64
        let tx' := H (H tx cellA) cellB
        let phase := if more ≠ 0#64 then 3 else 4
        CellSuffix H m post sets cash r phase more tx') :
      CellSuffix H m post sets cash r 3 count tx

/-- Row-by-row price and bearer-rights walk (phase `1`) into account settlement (phase `2`). -/
inductive Rows (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) :
    Nat → Word → Dg → Dg → Dg → Word → Word → Prop
  | row {i : Word} {prices ours theirs : Dg} {total unit : Word} (price : Word)
      (totalOk : total.toNat + price.toNat < 2^64)
      (totalLe :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let rr := recAt m (w64 14)
        let paid := a.a = 3#64 ∨ rr.b ≠ 0#64
        (total + price).toNat ≤ (if paid then t.c else 0#64).toNat)
      (expireFloor :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        a.a = 3#64 → (total + price).toNat = ((i + 1#64).toNat * t.c.toNat) / t.b.toNat)
      (later :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let home := MarginPlan.homeOf m
        let j := i + 1#64
        let total' := total + price
        let prices' := H prices ⟨i, price, 0#64, 0#64⟩
        let unit' := if i = a.c then price else unit
        let touched := a.a.toNat < 2 ∨ i = a.c
        let delta := if a.a = 0#64 then 0#64 - a.b else a.b
        let ours' := if touched then H (H ours home) ⟨i, delta, 0#64, 0#64⟩ else ours
        let theirs' := if touched then H (H theirs home) ⟨i, 0#64 - delta, 0#64, 0#64⟩ else theirs
        let phase := if j.toNat < t.b.toNat then 1 else 2
        Rows H m pre terms r phase j prices' ours' theirs' total' unit') :
      Rows H m pre terms r 1 i prices ours theirs total unit
  | account {i : Word} {prices ours theirs : Dg} {total unit : Word}
      (totalEq :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let rr := recAt m (w64 14)
        let paid := rr.b ≠ 0#64 ∨ 2 ≤ a.a.toNat
        total = if paid then t.c else 0#64)
      (preEq :
        let a := recAt m (w64 12)
        let rr := recAt m (w64 14)
        let done := rr.b ≠ 0#64
        pre = H (H terms ⟨a.d, rr.b, 0#64, 0#64⟩) (if done then prices else Dg.zero))
      (burnLe :
        let a := recAt m (w64 12)
        (if a.a = 1#64 then a.b else 0#64).toNat ≤ a.d.toNat)
      (setsSmall :
        let a := recAt m (w64 12)
        let burn := if a.a = 1#64 then a.b else 0#64
        let sets := if a.a = 0#64 then a.d + a.b else a.d - burn
        sets.toNat < lim)
      (valNoOverflow :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let rate := if 2 ≤ a.a.toNat then unit else t.c
        a.b.toNat * rate.toNat < 2^64)
      (valSmall :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let rate := if 2 ≤ a.a.toNat then unit else t.c
        (low a.b rate).toNat < lim)
      (suffix :
        let t := recAt m (w64 8)
        let a := recAt m (w64 12)
        let rr := recAt m (w64 14)
        let home := MarginPlan.homeOf m
        let holder := recAt m (w64 16)
        let mint := a.a = 0#64
        let redeem := 2 ≤ a.a.toNat
        let paid := rr.b ≠ 0#64 ∨ redeem
        let burn := if a.a = 1#64 then a.b else 0#64
        let sets := if mint then a.d + a.b else a.d - burn
        let post := H (H terms ⟨sets, if paid then 1#64 else 0#64, 0#64, 0#64⟩)
                      (if paid then prices else Dg.zero)
        let rate := if redeem then unit else t.c
        let val := low a.b rate
        let cash := if mint then val else 0#64 - val
        let salt := chainFrom H Dg.zero [⟨26#64, rr.a, 0#64, 0#64⟩, home, ours, holder, theirs]
        let tx := chainFrom H Dg.zero [H salt Dg.zero, home, holder]
        CellSuffix H m post sets cash r 3 (if redeem then 1#64 else t.b) tx) :
      Rows H m pre terms r 2 i prices ours theirs total unit

/-- Bearer-rights transition (actions `0..3`: mint, merge, redeem, expire-and-redeem). -/
def BearerAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let t := recAt m (w64 8)
  let a := recAt m (w64 12)
  let rr := recAt m (w64 14)
  let slot := (recAt m (w64 2)).b
  t.a = w64 0x50415254495431 ∧
  2 ≤ t.b.toNat ∧ t.b.toNat ≤ 16 ∧
  0 < t.c.toNat ∧ t.c.toNat < lim ∧
  terms = H t (recAt m (w64 10)) ∧
  a.a.toNat ≤ 3 ∧ 0 < a.b.toNat ∧ a.b.toNat < lim ∧ a.d.toNat < lim ∧ rr.b.toNat ≤ 1 ∧
  (a.a = 2#64 → rr.b = 1#64) ∧
  ¬ (rr.b = 1#64 ∧ (a.a = 0#64 ∨ a.a = 3#64)) ∧
  (a.a = 3#64 → t.d.toNat ≤ slot.toNat) ∧
  (a.a = 0#64 → slot.toNat < t.d.toNat) ∧
  a.c.toNat < (if 2 ≤ a.a.toNat then t.b else 1#64).toNat ∧
  Rows H m pre terms r 1 0#64 Dg.zero Dg.zero Dg.zero 0#64 0#64

/-- On-ledger range-feed settlement (action `5`, region `7`). -/
def ResolveAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let t := recAt m (w64 8)
  let name := recAt m (w64 10)
  let a := recAt m (w64 12)
  let rule := recAt m (w64 14)
  let feed := recAt m (w64 16)
  let authority := recAt m (w64 18)
  let home := MarginPlan.homeOf m
  let slot := (recAt m (w64 2)).b
  let salt := chainFrom H Dg.zero
    [⟨w64 PartitionFeed.readTag, rule.b, a.b, a.c⟩, home, feed, authority]
  let low := if a.b.toNat < rule.d.toNat then t.c else 0#64
  let high := t.c - low
  let prices := chainFrom H Dg.zero [⟨0#64, low, 0#64, 0#64⟩, ⟨1#64, high, 0#64, 0#64⟩]
  let post := H (H terms ⟨a.d, 1#64, 0#64, 0#64⟩) prices
  t.a = w64 0x50415254495431 ∧
  t.b = 2#64 ∧
  0 < t.c.toNat ∧ t.c.toNat < lim ∧
  a.a = 5#64 ∧ a.d.toNat < lim ∧
  rule.a = w64 PartitionFeed.rangeTag ∧
  feed = H ⟨w64 PartitionFeed.anchorTag, rule.b, 0#64, 0#64⟩ authority ∧
  name = chainFrom H Dg.zero [rule, feed, recAt m (w64 20)] ∧
  terms = H t name ∧
  pre = H (H terms ⟨a.d, 0#64, 0#64, 0#64⟩) Dg.zero ∧
  rule.c.toNat ≤ slot.toNat ∧ slot.toNat < t.d.toNat ∧
  feed ≠ Dealer.reserved H ∧ home ≠ feed ∧ rule.b.toNat < slot.toNat ∧
  recAt m (w64 0) = chainFrom H Dg.zero [H salt Dg.zero, home, feed] ∧
  Paid m r post a.d 0#64 0#64

/-- Deterministic even-failure price loop (region `9`) into settled `MarginPlan` commit (region `10`). -/
inductive ExpireRows (H : Comp) (m : Heap) (terms : Dg) (r : Word) :
    Nat → Word → Dg → Word → Prop
  | row {i : Word} {prices : Dg} {total : Word} (price : Word)
      (totalOk : total.toNat + price.toNat < 2^64)
      (totalLe : (total + price).toNat ≤ (recAt m (w64 8)).c.toNat)
      (floorEq : (total + price).toNat = ((i + 1#64).toNat * (recAt m (w64 8)).c.toNat) / (recAt m (w64 8)).b.toNat)
      (later :
        let j := i + 1#64
        let total' := total + price
        let prices' := H prices ⟨i, price, 0#64, 0#64⟩
        let phase := if j.toNat < (recAt m (w64 8)).b.toNat then 9 else 10
        ExpireRows H m terms r phase j prices' total') :
      ExpireRows H m terms r 9 i prices total
  | close {i : Word} {prices : Dg} {total : Word}
      (totalEq : total = (recAt m (w64 8)).c)
      (pricesMatch : prices = recAt m (w64 26 + ((recAt m (w64 12)).b <<< (2 : Nat))))
      (paid :
        let a := recAt m (w64 12)
        let post := H (H terms ⟨a.d, 1#64, 0#64, 0#64⟩) prices
        Paid m r post a.d 0#64 0#64) :
      ExpireRows H m terms r 10 i prices total

/-- Permissionless expired-partition settlement inside a `MarginPlan` release
(action `6`, regions `8, 9, 10`, allowing `sets = 0`, non-RIGHTS tx, zero cash). -/
def ExpireAccepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let t := recAt m (w64 8)
  let a := recAt m (w64 12)
  let plan := recAt m (w64 18)
  let slot := (recAt m (w64 2)).b
  t.a = w64 0x50415254495431 ∧
  2 ≤ t.b.toNat ∧ t.b.toNat ≤ 16 ∧
  0 < t.c.toNat ∧ t.c.toNat < lim ∧
  terms = H t (recAt m (w64 10)) ∧
  a.a = 6#64 ∧ a.d.toNat < lim ∧
  t.d.toNat ≤ slot.toNat ∧
  pre = H (H terms ⟨a.d, 0#64, 0#64, 0#64⟩) Dg.zero ∧
  MarginPlan.PlanValid H m plan ∧
  a.b.toNat < plan.b.toNat ∧
  MarginPlan.homeOf m = recAt m (w64 24 + (a.b <<< (2 : Nat))) ∧
  ExpireRows H m terms r 9 0#64 Dg.zero 0#64

/-- Whole-book acceptance for `PartitionRightsBook.book`:
- action `4`: read-only `MarginPlan.observe` (non-RIGHTS tx)
- action `5`: on-ledger `PartitionFeed.resolve` (non-RIGHTS 2-account tx)
- action `6`: permissionless expired `MarginPlan` settlement (`sets ≥ 0`, non-RIGHTS tx)
- actions `0..3`: bearer-rights mint/merge/redeem/expire (RIGHTS-terminated tx). -/
def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  ((recAt m (w64 12)).a = 4#64 ∧ MarginPlan.ObserveAccepted H m pre terms r) ∨
  ((recAt m (w64 12)).a = 5#64 ∧ ResolveAccepted H m pre terms r) ∨
  ((recAt m (w64 12)).a = 6#64 ∧ ExpireAccepted H m pre terms r) ∨
  ((recAt m (w64 12)).a ≠ 4#64 ∧ (recAt m (w64 12)).a ≠ 5#64 ∧ (recAt m (w64 12)).a ≠ 6#64 ∧
    BearerAccepted H m pre terms r)

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r =>
      Rows H m (dgAt cs 0) (dgAt cs 4) r 1 i (dgAt cs 8) (dgAt cs 12) (dgAt cs 16)
        (cs.getD 20 0#64) (cs.getD 21 0#64)
  | 2, m, i, _, cs, r =>
      Rows H m (dgAt cs 0) (dgAt cs 4) r 2 i (dgAt cs 8) (dgAt cs 12) (dgAt cs 16)
        (cs.getD 20 0#64) (cs.getD 21 0#64)
  | 3, m, cnt, _, cs, r =>
      CellSuffix H m (dgAt cs 0) (cs.getD 8 0#64) (cs.getD 9 0#64) r 3 cnt (dgAt cs 4)
  | 4, m, _, _, cs, r =>
      CellSuffix H m (dgAt cs 0) (cs.getD 8 0#64) (cs.getD 9 0#64) r 4 0#64 (dgAt cs 4)
  | 5, m, _, _, cs, r => MarginPlan.ObserveAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 6, m, _, _, cs, r => BearerAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 7, m, _, _, cs, r => ResolveAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 8, m, _, _, cs, r => ExpireAccepted H m (dgAt cs 0) (dgAt cs 4) r
  | 9, m, i, _, cs, r => ExpireRows H m (dgAt cs 0) r 9 i (dgAt cs 4) (cs.getD 8 0#64)
  | 10, m, i, _, cs, r => ExpireRows H m (dgAt cs 0) r 10 i (dgAt cs 4) (cs.getD 8 0#64)
  | _, _, _, _, _, _ => True

theorem rowInputs {cs : List Word} (hv : ∀ i < 22, V (2 + i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧
    (dwAt 10).v V = dgAt cs 8 ∧ (dwAt 14).v V = dgAt cs 12 ∧
    (dwAt 18).v V = dgAt cs 16 ∧ V 22 = cs.getD 20 0#64 ∧ V 23 = cs.getD 21 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   Dg.ext (hv 8 (by decide)) (hv 9 (by decide)) (hv 10 (by decide)) (hv 11 (by decide)),
   Dg.ext (hv 12 (by decide)) (hv 13 (by decide)) (hv 14 (by decide)) (hv 15 (by decide)),
   Dg.ext (hv 16 (by decide)) (hv 17 (by decide)) (hv 18 (by decide)) (hv 19 (by decide)),
   hv 20 (by decide), hv 21 (by decide)⟩

theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 4 10 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpost, htx, hsets, hcash⟩ := Dealer.namesInputs hv
  show SemBWP m sponge _ v _ true _ e close (fun r _ _ =>
    CellSuffix H m (dgAt cs 0) (cs.getD 8 0#64) (cs.getD 9 0#64) (v r.id) 4 0#64 (dgAt cs 4))
  rw [← hpost, ← htx, ← hsets, ← hcash]
  unfold close lit
  bstep z hz
  bstep k28 hk28
  bstep tp htp
  bfrag chainM_bwp hs _ (by dlt) (by dall) with last hlast
  bfrag hashD_bwp hs (by dlt) (by dlt) with txEnd htxEnd
  gread 0 actual hactual
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  refine CellSuffix.close ?_ ?_
  · have h := hsame rfl
    rw [htxEnd.1, hactual, hlast.1] at h
    simpa only [Dealer.reserved, List.map_cons, List.map_nil, DW.v, hz, hk28, htp,
      Dg.zero, show w64 28 = 28#64 from rfl, show w64 0 = 0#64 from rfl] using h
  · rw [hz] at hpaid; exact hpaid

theorem cells_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 3 10 "cells" cells) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m cnt _ cs _ v e hcnt _ hv
  obtain ⟨hpost, htx, hsets, hcash⟩ := Dealer.namesInputs hv
  show SemBWP m sponge _ v _ true _ e cells (fun r _ _ =>
    CellSuffix H m (dgAt cs 0) (cs.getD 8 0#64) (cs.getD 9 0#64) (v r.id) 3 cnt (dgAt cs 4))
  rw [← hpost, ← htx, ← hsets, ← hcash, ← hcnt]
  unfold cells lit
  dsimp only
  refine (readD_bwp (by vlt)).step ?_
  intro cA _ _ _ ⟨_, ⟨_, _, _, _⟩, hcA⟩
  bstep p2 hp2
  refine (readD_bwp (by vlt)).step ?_
  intro cB _ _ _ ⟨_, ⟨_, _, _, _⟩, hcB⟩
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro tx' _ _ _ ⟨_, ⟨_, _, _, _⟩, htx'⟩
  bstep k1 hk1
  bstep more hmore
  bstep nz hnz
  bstep k3 h3
  bstep k4 h4
  bstep go hgo
  bstep p4 hp4
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hgo, hnz, maskOf_getLsbD_zero, h3, h4] at c
  refine CellSuffix.step (cA.v v) (cB.v v) ?_
  have htx_eq : tx'.v v = H (H ((dwAt 6).v v) (cA.v v)) (cB.v v) := by
    rw [(htx' rfl).1]; rfl
  have hm_eq : v more.id = v 0 - 1#64 := by rw [hmore, hk1]; rfl
  by_cases hne : v more.id ≠ 0#64
  · have hne' : decide (v more.id ≠ 0#64) = true := decide_eq_true hne
    rw [hne', ite_eq_left rfl] at c
    change CellSuffix H m ((dwAt 2).v v) (v 10) (v 11) (v r.id) 3 (v more.id) (tx'.v v) at c
    dsimp only
    rw [← hm_eq, ite_eq_left hne, ← htx_eq]; exact c
  · have hne' : decide (v more.id ≠ 0#64) = false := decide_eq_false hne
    rw [hne', ite_eq_right (by decide)] at c
    change CellSuffix H m ((dwAt 2).v v) (v 10) (v 11) (v r.id) 4 0#64 (tx'.v v) at c
    have hm0 : v more.id = 0#64 := Classical.not_not.mp hne
    dsimp only
    rw [← hm_eq, ite_eq_right hne, hm0, ← htx_eq]; exact c

theorem observe_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 5 8 "observe" MarginPlan.observe) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre, hterms⟩ := Bands.inputs hv
  simp only [contracts, ← hpre, ← hterms]
  exact MarginPlan.observe_bwp hs (by decide)

theorem account_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 22 "account" account) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨hpre, hterms, hpr, hours, htheirs, htot, hunit⟩ := rowInputs hv
  show SemBWP m sponge _ v _ true _ e account (fun r _ _ =>
    Rows H m (dgAt cs 0) (dgAt cs 4) (v r.id) 2 i (dgAt cs 8) (dgAt cs 12) (dgAt cs 16)
      (cs.getD 20 0#64) (cs.getD 21 0#64))
  rw [← hpre, ← hterms, ← hpr, ← hours, ← htheirs, ← htot, ← hunit, ← hi]
  unfold account next lit
  dsimp only
  bstep z hz
  bstep one hone
  gread 8 t ht
  gread 12 a ha
  gread 14 rr hrr
  gread 2 place hplace
  gread 4 middle hmid
  gread 16 holder hholder
  bstep mint hmint
  bstep k2 hk2
  ble redeem hredeem
  bstep done hdone
  bstep paid hpaid_b
  bstep wantTot hwantTot
  bstep _tot htotEq
  bfrag hashD_bwp hs (by dlt) (by dlt) with old hold
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro oldPr _ _ _ ⟨_, ⟨_, _, _, _⟩, holdPr⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with preExpect hpreExpect
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreSame⟩
  bstep isMerge hisMerge
  bstep burn hburn
  gle hburnLe
  bstep addS haddS
  bstep subS hsubS
  bstep sets hsets
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hsetsSmall⟩
  bstep paidW hpaidW
  bfrag hashD_bwp hs (by dlt) (by dlt) with st hst
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro newPr _ _ _ ⟨_, ⟨_, _, _, _⟩, hnewPr⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro post _ _ _ ⟨_, ⟨_, _, _, _⟩, hpost⟩
  bstep rate hrate
  refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
  intro val _ _ _ ⟨_, ⟨_, _⟩, vlo, vhi⟩
  bstep _valHi hvalHi
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hvalSmall⟩
  bstep negVal hnegVal
  bstep cash hcash
  bstep k26 hk26
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt hsalt
  bfrag hashD_bwp hs (by dlt) (by dlt) with hs0 hhs0
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro tx _ _ _ ⟨_, ⟨_, _, _, _⟩, htx⟩
  bstep cnt hcnt
  bstep k3 h3
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h3] at c
  change CellSuffix H m (post.v v) (v sets.id) (v cash.id) (v r.id) 3 (v cnt.id) (tx.v v) at c
  have hta : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  have htb : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have htd : v a.d.id = (recAt m (w64 12)).d := congrArg Dg.d ha
  have htc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have htbb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have hrra : v rr.a.id = (recAt m (w64 14)).a := congrArg Dg.a hrr
  have hrrb : v rr.b.id = (recAt m (w64 14)).b := congrArg Dg.b hrr
  have hmint' : (v mint.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 0#64) := by
    rw [hmint, maskOf_getLsbD_zero, hz, hta]; rfl
  have hredeem' : (v redeem.id).getLsbD 0 = decide (2 ≤ (recAt m (w64 12)).a.toNat) := by
    rw [hredeem, maskOf_getLsbD_zero, hk2, hta]; rfl
  have hdone' : (v done.id).getLsbD 0 = decide ((recAt m (w64 14)).b ≠ 0#64) := by
    rw [hdone, maskOf_getLsbD_zero, hrrb]
  have hpaid' : (v paid.id).getLsbD 0 = decide ((recAt m (w64 14)).b ≠ 0#64 ∨ 2 ≤ (recAt m (w64 12)).a.toNat) := by
    rw [hpaid_b, BitVec.getLsbD_or, hdone', hredeem']; simp
  have hmerge' : (v isMerge.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 1#64) := by
    rw [hisMerge, maskOf_getLsbD_zero, hone, hta]; rfl
  have hburn_eq : v burn.id = if (recAt m (w64 12)).a = 1#64 then (recAt m (w64 12)).b else 0#64 := by
    rw [hburn, hmerge', htb, hz]; simp [show w64 0 = 0#64 from rfl]
  have hsets_eq : v sets.id =
      if (recAt m (w64 12)).a = 0#64 then (recAt m (w64 12)).d + (recAt m (w64 12)).b
      else (recAt m (w64 12)).d - (if (recAt m (w64 12)).a = 1#64 then (recAt m (w64 12)).b else 0#64) := by
    rw [hsets, hmint', haddS, hsubS, htd, htb, hburn_eq]; simp
  have hrate_eq : v rate.id = if 2 ≤ (recAt m (w64 12)).a.toNat then v 23 else (recAt m (w64 8)).c := by
    rw [hrate, hredeem', htc]; simp
  have hval_noov : (recAt m (w64 12)).b.toNat * (if 2 ≤ (recAt m (w64 12)).a.toNat then v 23 else (recAt m (w64 8)).c).toNat < 2^64 := by
    have hp := product (v a.b.id) (v rate.id)
    rw [← vlo, ← vhi, hvalHi, hz, htb, hrate_eq] at hp
    unfold join at hp
    simp only [w64, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] at hp
    have hlt := (v val.1.id).isLt
    rw [hp] at hlt
    exact hlt
  have hval_eq : v val.1.id = low (recAt m (w64 12)).b (if 2 ≤ (recAt m (w64 12)).a.toNat then v 23 else (recAt m (w64 8)).c) := by
    rw [vlo, htb, hrate_eq]
  have hhome : (⟨v place.c.id, v place.d.id, v middle.a.id, v middle.b.id⟩ : Dg) = MarginPlan.homeOf m := by
    unfold MarginPlan.homeOf
    rw [← hplace, ← hmid]; rfl
  refine Rows.account ?_ ?_ ?_ ?_ hval_noov ?_ ?_
  · dsimp only; rw [htotEq, hwantTot, hpaid', htc, hz]; simp [show w64 0 = 0#64 from rfl]
  · dsimp only
    have hp := hpreSame rfl
    rw [hpreExpect.1, hold.1, holdPr, hdone'] at hp
    simpa only [DW.v, htd, hrrb, hz, Dg.zero, decide_eq_true_eq, show w64 0 = 0#64 from rfl] using hp
  · dsimp only; rw [hburn_eq, htd] at hburnLe; exact hburnLe
  · dsimp only; rw [← hsets_eq]; exact hsetsSmall rfl
  · dsimp only; rw [← hval_eq]; exact hvalSmall rfl
  · dsimp only
    have hpost_eq : post.v v =
        H (H ((dwAt 6).v v) ⟨v sets.id, if (recAt m (w64 14)).b ≠ 0#64 ∨ 2 ≤ (recAt m (w64 12)).a.toNat then 1#64 else 0#64, 0#64, 0#64⟩)
          (if (recAt m (w64 14)).b ≠ 0#64 ∨ 2 ≤ (recAt m (w64 12)).a.toNat then (dwAt 10).v v else Dg.zero) := by
      rw [(hpost rfl).1, hst.1, hnewPr]
      dsimp only [DW.v]
      rw [hpaidW, hpaid', hone, hz]
      simp only [Dg.zero, decide_eq_true_eq, show w64 0 = 0#64 from rfl, show w64 1 = 1#64 from rfl]
    have hcash_eq : v cash.id =
        if (recAt m (w64 12)).a = 0#64 then v val.1.id else 0#64 - v val.1.id := by
      rw [hcash, hmint', hnegVal, hz]; simp [show w64 0 = 0#64 from rfl]
    have hcnt_eq : v cnt.id = if 2 ≤ (recAt m (w64 12)).a.toNat then 1#64 else (recAt m (w64 8)).b := by
      rw [hcnt, hredeem', hone, htbb]; simp [show w64 1 = 1#64 from rfl]
    have htx_eq : tx.v v =
        chainFrom H Dg.zero
          [H (chainFrom H Dg.zero [⟨26#64, (recAt m (w64 14)).a, 0#64, 0#64⟩, MarginPlan.homeOf m, (dwAt 14).v v, recAt m (w64 16), (dwAt 18).v v]) Dg.zero,
           MarginPlan.homeOf m, recAt m (w64 16)] := by
      rw [(htx rfl).1]
      simp only [List.map_cons, List.map_nil, hhs0.1, hsalt.1, hholder]
      simp only [DW.v, hz, hk26, hrra, Dg.zero, hhome,
        show w64 0 = 0#64 from rfl, show w64 26 = 26#64 from rfl]
    rw [hpost_eq, hsets_eq, hcash_eq, hval_eq, hcnt_eq, htx_eq] at c
    exact c

theorem bwp_skip {α : Type} {body : SemM α} {gVal : Bool} :
    SemBWP mem sponge CallOk V g gVal n es body (fun _ n' _ => n ≤ n') :=
  ⟨fun _ _ _ _ _ _ => ((body g).wf n 0 []).2.2.2.2.1⟩

theorem bwp_withGuard_unit {cond : W .mask} {body : SemM Unit} {P : Prop}
    (hcond : cond.id < n)
    (htrue : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt), n < n₀ → g'.id < n₀ →
      (V cond.id).getLsbD 0 = true →
      SemBWP mem sponge CallOk V g' true n₀ es_g body (fun _ n₁ _ => n₀ ≤ n₁ ∧ P)) :
    SemBWP mem sponge CallOk V g true n es (withGuard cond body) (fun _ n' _ =>
      n ≤ n' ∧ ((V cond.id).getLsbD 0 = true → P)) := by
  refine bwp_withGuard_tail hcond fun g' n₀ es_g hn hg' => ?_
  cases hc : (V cond.id).getLsbD 0
  · exact bwp_skip.weaken fun _ _ _ hle _ => ⟨by omega, fun h => by cases h⟩
  · exact (htrue g' n₀ es_g hn hg' hc).weaken fun _ _ _ _ ⟨hle, hp⟩ => ⟨by omega, fun _ => hp⟩

theorem row_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 22 "row" row) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨hpre, hterms, hpr, hours, htheirs, htot, hunit⟩ := rowInputs hv
  show SemBWP m sponge _ v _ true _ e row (fun r _ _ =>
    Rows H m (dgAt cs 0) (dgAt cs 4) (v r.id) 1 i (dgAt cs 8) (dgAt cs 12) (dgAt cs 16)
      (cs.getD 20 0#64) (cs.getD 21 0#64))
  rw [← hpre, ← hterms, ← hpr, ← hours, ← htheirs, ← htot, ← hunit, ← hi]
  unfold row lit
  dsimp only
  bstep z hz
  gread 8 t ht
  gread 12 a ha
  gread 14 rr hrr
  gread 2 place hplace
  gread 4 middle hmid
  refine (readD_bwp (by vlt)).step ?_
  intro prBlock _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  bstep j hj
  bstep k3 hk3
  bstep expire hexpire
  bstep rnz hrnz
  bstep paid hpaid_b
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with total' htotal'
  bstep maxTot hmaxTot
  gle htotLe
  refine (bwp_withGuard_unit (P := (v total'.id).toNat = (v j.id).toNat * (v t.c.id).toNat / (v t.b.id).toNat)
      (by vlt) fun g' _ _ _ _ _ => ?_).step ?_
  · refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
    intro prod _ _ _ ⟨_, ⟨_, _⟩, plo, phi⟩
    refine (checkDiv_bwp (by vlt) (by vlt) (by vlt) (by vlt)).weaken ?_
    intro _ _ _ _ ⟨_, _, hdiv⟩
    refine ⟨by omega, ?_⟩
    have hpr_eq : readWide v prod = (v j.id).toNat * (v t.c.id).toNat := by
      unfold readWide; rw [plo, phi, product]
    rw [hpr_eq] at hdiv
    exact hdiv.symm
  intro _ _ _ _ ⟨_, hexpFloor⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro prices' _ _ _ ⟨_, ⟨_, _, _, _⟩, hprices'⟩
  bstep here hhere
  bstep unit' hunit'
  bstep k2 hk2
  bstep lt2 hlt2
  bstep touched htouched
  bstep isMint hisMint
  bstep negAb hnegAb
  bstep delta hdelta
  bfrag chainM_bwp hs _ (by dlt) (by dall) with issuer' hissuer'
  bstep negDelta hnegDelta
  bfrag chainM_bwp hs _ (by dlt) (by dall) with holder' hholder'
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro ours' _ _ _ ⟨_, ⟨_, _, _, _⟩, hours'⟩
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro theirs' _ _ _ ⟨_, ⟨_, _, _, _⟩, htheirs'⟩
  bstep ltB hltB
  bstep k1 h1
  bstep k2_ h2_
  bstep go hgo
  bstep ptr' hptr'
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hgo, hltB, maskOf_getLsbD_zero, h1, h2_] at c
  have hta : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  have htb : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have htc_a : v a.c.id = (recAt m (w64 12)).c := congrArg Dg.c ha
  have htbb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have htcc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have hrrb : v rr.b.id = (recAt m (w64 14)).b := congrArg Dg.b hrr
  have hhome : (⟨v place.c.id, v place.d.id, v middle.a.id, v middle.b.id⟩ : Dg) = MarginPlan.homeOf m := by
    unfold MarginPlan.homeOf; rw [← hplace, ← hmid]; rfl
  have htot_add : v total'.id = v 22 + v prBlock.a.id := by
    apply BitVec.eq_of_toNat_eq
    dsimp only at htotal'
    rw [BitVec.toNat_add, htotal', Nat.mod_eq_of_lt]
    have := (v total'.id).isLt; omega
  have htot_noov : (v 22).toNat + (v prBlock.a.id).toNat < 2^64 := by
    dsimp only at htotal'
    have := (v total'.id).isLt; omega
  have hexp_bit : (v expire.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 3#64) := by
    rw [hexpire, maskOf_getLsbD_zero, hk3, hta]; rfl
  have hpaid_bit : (v paid.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 3#64 ∨ (recAt m (w64 14)).b ≠ 0#64) := by
    rw [hpaid_b, BitVec.getLsbD_or, hexp_bit, hrnz, maskOf_getLsbD_zero, hrrb]; simp
  have htot_le' : (v 22 + v prBlock.a.id).toNat ≤
      (if (recAt m (w64 12)).a = 3#64 ∨ (recAt m (w64 14)).b ≠ 0#64 then (recAt m (w64 8)).c else 0#64).toNat := by
    rw [← htot_add]
    rw [hmaxTot, hpaid_bit, htcc, hz] at htotLe
    simpa only [decide_eq_true_eq, show w64 0 = 0#64 from rfl] using htotLe
  have hexp_floor' : (recAt m (w64 12)).a = 3#64 →
      (v 22 + v prBlock.a.id).toNat = ((v 0 + 1#64).toNat * (recAt m (w64 8)).c.toNat) / (recAt m (w64 8)).b.toNat := by
    intro h3eq
    have hb : (v expire.id).getLsbD 0 = true := by rw [hexp_bit]; simp [h3eq]
    have hf := hexpFloor hb
    rw [← htot_add, hf, hj, htcc, htbb]
  refine Rows.row (v prBlock.a.id) htot_noov htot_le' hexp_floor' ?_
  have hpr'_eq : prices'.v v = H ((dwAt 10).v v) ⟨v 0, v prBlock.a.id, 0#64, 0#64⟩ := by
    rw [(hprices' rfl).1]; simp only [DW.v, hz, show w64 0 = 0#64 from rfl]
  have hunit'_eq : v unit'.id = if v 0 = (recAt m (w64 12)).c then v prBlock.a.id else v 23 := by
    rw [hunit', hhere, maskOf_getLsbD_zero, htc_a]; simp
  have htch_bit : (v touched.id).getLsbD 0 = decide ((recAt m (w64 12)).a.toNat < 2 ∨ v 0 = (recAt m (w64 12)).c) := by
    rw [htouched, BitVec.getLsbD_or, hlt2, hhere, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hk2, hta, htc_a]
    have hk2n : (w64 2).toNat = 2 := rfl
    rw [hk2n]
    by_cases h1 : (recAt m (w64 12)).a.toNat < 2 <;> by_cases h2 : v 0 = (recAt m (w64 12)).c <;> simp [h1, h2]
  have hdelta_eq : v delta.id = if (recAt m (w64 12)).a = 0#64 then 0#64 - (recAt m (w64 12)).b else (recAt m (w64 12)).b := by
    rw [hdelta, hisMint, maskOf_getLsbD_zero, hnegAb, hz, hta, htb]; simp [show w64 0 = 0#64 from rfl]
  have hours'_eq : ours'.v v =
      if (recAt m (w64 12)).a.toNat < 2 ∨ v 0 = (recAt m (w64 12)).c then
        H (H ((dwAt 14).v v) (MarginPlan.homeOf m)) ⟨v 0, v delta.id, 0#64, 0#64⟩
      else (dwAt 14).v v := by
    rw [hours', htch_bit, hissuer'.1]
    simp only [List.map_cons, List.map_nil, chainFrom, List.foldl_cons, List.foldl_nil, DW.v, hz, hhome,
      decide_eq_true_eq, show w64 0 = 0#64 from rfl]
  have htheirs'_eq : theirs'.v v =
      if (recAt m (w64 12)).a.toNat < 2 ∨ v 0 = (recAt m (w64 12)).c then
        H (H ((dwAt 18).v v) (MarginPlan.homeOf m)) ⟨v 0, 0#64 - v delta.id, 0#64, 0#64⟩
      else (dwAt 18).v v := by
    rw [htheirs', htch_bit, hholder'.1]
    simp only [List.map_cons, List.map_nil, chainFrom, List.foldl_cons, List.foldl_nil, DW.v, hnegDelta, hz, hhome,
      decide_eq_true_eq, show w64 0 = 0#64 from rfl]
  by_cases hmore : (v j.id).toNat < (v t.b.id).toNat
  · have hmore_b : decide ((v j.id).toNat < (v t.b.id).toNat) = true := decide_eq_true hmore
    rw [hmore_b, ite_eq_left rfl] at c
    change Rows H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) 1 (v j.id) (prices'.v v) (ours'.v v) (theirs'.v v) (v total'.id) (v unit'.id) at c
    have hmore' : (v 0 + 1#64).toNat < (recAt m (w64 8)).b.toNat := by rw [← hj, ← htbb]; exact hmore
    dsimp only
    rw [ite_eq_left hmore']
    rw [hj, hpr'_eq, hours'_eq, htheirs'_eq, hdelta_eq, htot_add, hunit'_eq] at c
    exact c
  · have hmore_b : decide ((v j.id).toNat < (v t.b.id).toNat) = false := decide_eq_false hmore
    rw [hmore_b, ite_eq_right (by decide)] at c
    change Rows H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) 2 (v j.id) (prices'.v v) (ours'.v v) (theirs'.v v) (v total'.id) (v unit'.id) at c
    have hmore' : ¬ (v 0 + 1#64).toNat < (recAt m (w64 8)).b.toNat := by rw [← hj, ← htbb]; exact hmore
    dsimp only
    rw [ite_eq_right hmore']
    rw [hj, hpr'_eq, hours'_eq, htheirs'_eq, hdelta_eq, htot_add, hunit'_eq] at c
    exact c

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 6 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre, hterms⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ =>
    BearerAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre, ← hterms]
  unfold entry next lit
  dsimp only
  bstep z hz
  bstep one hone
  gread 8 t ht
  gread 12 a ha
  gread 14 rr hrr
  bstep tag htag
  bstep _ta htaEq
  bstep k2 hk2
  gle hbMin
  bstep k16 hk16
  gle hbMax
  bstep _tcPos htcPos
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, htcSmall⟩
  gread 10 name hname
  bfrag hashD_bwp hs (by dlt) (by dlt) with hcomb hcomb_
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsSame⟩
  bstep k3 hk3
  gle haMax
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, habSmall⟩
  bstep _abPos habPos
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hadSmall⟩
  gle hrbMax
  bstep mint hmint
  bstep k2' hk2'
  ble redeem hredeem
  bstep k3' hk3'
  bstep expire hexpire
  bstep done hdone
  bstep k2'' hk2''
  bstep isRed2 hisRed2
  bstep notRed2 hnotRed2
  bstep okRed2 hokRed2
  bstep _okRed2 hredDone
  bstep mintOrExp hmintOrExp
  bstep badDone hbadDone
  bstep notBad hnotBad
  bstep _notBad hnoDoneMintExp
  gread 2 place hplace
  bstep notExp hnotExp
  ble dlLe hdlLe
  bstep okExp hokExp
  bstep _okExp hexpSlot
  bstep notMint hnotMint
  bstep slLt hslLt
  bstep okMint hokMint
  bstep _okMint hmintSlot
  bstep legCap hlegCap
  bstep _legLt hlegLt
  bstep p18 hp18
  bstep k1 h1
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1] at c
  have hta : v t.a.id = (recAt m (w64 8)).a := congrArg Dg.a ht
  have htb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have htc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have htd : v t.d.id = (recAt m (w64 8)).d := congrArg Dg.d ht
  have haa : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  have hab : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have hac : v a.c.id = (recAt m (w64 12)).c := congrArg Dg.c ha
  have had : v a.d.id = (recAt m (w64 12)).d := congrArg Dg.d ha
  have hrrb : v rr.b.id = (recAt m (w64 14)).b := congrArg Dg.b hrr
  have hslot : v place.b.id = (recAt m (w64 2)).b := congrArg Dg.b hplace
  have hmint_b : (v mint.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 0#64) := by
    rw [hmint, maskOf_getLsbD_zero, hz, haa]; rfl
  have hexp_b : (v expire.id).getLsbD 0 = decide ((recAt m (w64 12)).a = 3#64) := by
    rw [hexpire, maskOf_getLsbD_zero, hk3', haa]; rfl
  have hdone_b : (v done.id).getLsbD 0 = decide ((recAt m (w64 14)).b = 1#64) := by
    rw [hdone, maskOf_getLsbD_zero, hone, hrrb]; rfl
  have hredeem_b : (v redeem.id).getLsbD 0 = decide (2 ≤ (recAt m (w64 12)).a.toNat) := by
    rw [hredeem, maskOf_getLsbD_zero, hk2', haa]; rfl
  change Rows H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) 1 (v z.id)
    ⟨v z.id, v z.id, v z.id, v z.id⟩ ⟨v z.id, v z.id, v z.id, v z.id⟩
    ⟨v z.id, v z.id, v z.id, v z.id⟩ (v z.id) (v z.id) at c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hta, htaEq, htag]
  · rw [← htb]; rw [hk2] at hbMin; exact hbMin
  · rw [← htb]; rw [hk16] at hbMax; exact hbMax
  · rw [← htc]; rw [hz] at htcPos; exact htcPos
  · rw [← htc]; exact htcSmall rfl
  · have := htermsSame rfl; rw [hcomb_.1, ht, hname] at this; exact this
  · rw [← haa]; rw [hk3] at haMax; exact haMax
  · rw [← hab]; rw [hz] at habPos; exact habPos
  · rw [← hab]; exact habSmall rfl
  · rw [← had]; exact hadSmall rfl
  · rw [← hrrb]; rw [hone] at hrbMax; exact hrbMax
  · intro ha2
    rw [hokRed2, BitVec.getLsbD_or, hnotRed2, BitVec.getLsbD_not, hisRed2, maskOf_getLsbD_zero, hk2'', haa, hdone_b] at hredDone
    simp [ha2, show w64 2 = 2#64 from rfl] at hredDone
    exact hredDone
  · rintro ⟨hd1, h0 | h3⟩
    · rw [hnotBad, BitVec.getLsbD_not, hbadDone, BitVec.getLsbD_and, hdone_b, hmintOrExp, BitVec.getLsbD_or, hmint_b, hexp_b] at hnoDoneMintExp
      simp [hd1, h0] at hnoDoneMintExp
    · rw [hnotBad, BitVec.getLsbD_not, hbadDone, BitVec.getLsbD_and, hdone_b, hmintOrExp, BitVec.getLsbD_or, hmint_b, hexp_b] at hnoDoneMintExp
      simp [hd1, h3] at hnoDoneMintExp
  · intro ha3
    rw [hokExp, BitVec.getLsbD_or, hnotExp, BitVec.getLsbD_not, hexp_b, hdlLe, maskOf_getLsbD_zero, htd, hslot] at hexpSlot
    simp [ha3] at hexpSlot
    exact hexpSlot
  · intro ha0
    rw [hokMint, BitVec.getLsbD_or, hnotMint, BitVec.getLsbD_not, hmint_b, hslLt, maskOf_getLsbD_zero, htd, hslot] at hmintSlot
    simp [ha0] at hmintSlot
    exact hmintSlot
  · rw [hlegCap, hredeem_b, htb, hone] at hlegLt
    rw [← hac]; simpa only [decide_eq_true_eq, show w64 1 = 1#64 from rfl] using hlegLt
  · rw [hz] at c; exact c

theorem expireInputs {cs : List Word} (hv : ∀ i < 9, V (2 + i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧ V 10 = cs.getD 8 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide)⟩

theorem distinct_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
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

theorem notRights_bwp (hs : IsComp H Q sponge) {x : DW} (hx : x.Lt n) :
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

theorem pair_bwp (hs : IsComp H Q sponge) {issuer feed terms : DW} {t x num : U}
    (hi : issuer.Lt n) (hf : feed.Lt n) (ht : terms.Lt n)
    (ht' : t.id < n) (hx' : x.id < n) (hn' : num.id < n) :
    SemBWP mem sponge CallOk V g true n es (PartitionFeed.pair issuer feed terms t x num) (fun _ n' _ =>
      n ≤ n' ∧
      feed.v V ≠ Dealer.reserved H ∧
      issuer.v V ≠ feed.v V ∧
      (V t.id).toNat < (recAt mem (w64 2)).b.toNat ∧
      recAt mem (w64 0) =
        chainFrom H Dg.zero
          [H (chainFrom H Dg.zero [⟨w64 PartitionFeed.readTag, V t.id, V x.id, V num.id⟩,
                issuer.v V, feed.v V, terms.v V]) Dg.zero,
           issuer.v V, feed.v V]) := by
  unfold PartitionFeed.pair lit
  bstep z hz
  refine (notRights_bwp hs (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnr⟩
  refine (distinct_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hdist⟩
  gread 2 place hplace
  bstep _tlt htlt
  bstep rtag hrtag
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt hsalt
  gread 0 actual hactual
  bfrag hashD_bwp hs (by dlt) (by dlt) with hs0 hhs0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx htx
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, hnr, hdist, ?_, ?_⟩
  · have hb : V place.b.id = (recAt mem (w64 2)).b := congrArg Dg.b hplace
    rw [hb] at htlt; exact htlt
  · have h := hsame rfl
    rw [hactual, htx.1] at h
    simp only [List.map_cons, List.map_nil] at h
    rw [hhs0.1, hsalt.1] at h
    simpa only [List.map_cons, List.map_nil, DW.v, hz, hrtag, Dg.zero,
      show w64 0 = 0#64 from rfl] using h

theorem resolve_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 7 8 "resolve" PartitionFeed.resolve) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre, hterms⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e PartitionFeed.resolve (fun r _ _ =>
    ResolveAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre, ← hterms]
  unfold PartitionFeed.resolve lit
  dsimp only
  bstep z hz
  bstep one hone
  gread 8 t ht
  gread 10 name hname
  gread 12 a ha
  gread 14 rule hrule
  gread 16 feed hfeed
  gread 18 auth hauth
  bstep ptag hptag
  bstep _ta htaEq
  bstep k2 hk2
  bstep _tb htbEq
  bstep _tcPos htcPos
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, htcSmall⟩
  bstep k5 hk5
  bstep _aa haaEq
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hadSmall⟩
  bstep rtag hrtag
  bstep _ra hraEq
  bstep atag hatag
  bfrag hashD_bwp hs (by dlt) (by dlt) with fh hfh
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hfeedEq⟩
  gread 20 mkt hmkt
  bfrag chainM_bwp hs _ (by dlt) (by dall) with nh hnh
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnameEq⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with th hth
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsEq⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre1 hpre1
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre2 hpre2
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  gread 2 place hplace
  gle hopensLe
  bstep _slLt hslLt
  refine MarginPlan.home_bwp.step ?_
  intro hm _ _ _ ⟨_, ⟨_, _, _, _⟩, hhm⟩
  refine (pair_bwp hs (by dlt) (by dlt) (by dlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hnr, hdist, hruleSl, htxEq⟩
  bstep ltCut hltCut
  bstep low hlow
  bstep high hhigh
  bfrag chainM_bwp hs _ (by dlt) (by dall) with prices hprices
  bfrag hashD_bwp hs (by dlt) (by dlt) with st hst
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hpost
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  have hta : v t.a.id = (recAt m (w64 8)).a := congrArg Dg.a ht
  have htb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have htc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have htd : v t.d.id = (recAt m (w64 8)).d := congrArg Dg.d ht
  have haa : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  have hab : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have hac : v a.c.id = (recAt m (w64 12)).c := congrArg Dg.c ha
  have had : v a.d.id = (recAt m (w64 12)).d := congrArg Dg.d ha
  have hra : v rule.a.id = (recAt m (w64 14)).a := congrArg Dg.a hrule
  have hrb : v rule.b.id = (recAt m (w64 14)).b := congrArg Dg.b hrule
  have hrc : v rule.c.id = (recAt m (w64 14)).c := congrArg Dg.c hrule
  have hrd : v rule.d.id = (recAt m (w64 14)).d := congrArg Dg.d hrule
  have hsl : v place.b.id = (recAt m (w64 2)).b := congrArg Dg.b hplace
  have hlow_eq : v low.id = if (recAt m (w64 12)).b.toNat < (recAt m (w64 14)).d.toNat then (recAt m (w64 8)).c else 0#64 := by
    rw [hlow, hltCut, maskOf_getLsbD_zero, hab, hrd, htc, hz]; simp [show w64 0 = 0#64 from rfl]
  have hhigh_eq : v high.id = (recAt m (w64 8)).c - (if (recAt m (w64 12)).b.toNat < (recAt m (w64 14)).d.toNat then (recAt m (w64 8)).c else 0#64) := by
    rw [hhigh, htc, hlow_eq]
  have hpost_eq : post.v v =
      H (H ((dwAt 6).v v) ⟨(recAt m (w64 12)).d, 1#64, 0#64, 0#64⟩)
        (chainFrom H Dg.zero
          [⟨0#64, if (recAt m (w64 12)).b.toNat < (recAt m (w64 14)).d.toNat then (recAt m (w64 8)).c else 0#64, 0#64, 0#64⟩,
           ⟨1#64, (recAt m (w64 8)).c - (if (recAt m (w64 12)).b.toNat < (recAt m (w64 14)).d.toNat then (recAt m (w64 8)).c else 0#64), 0#64, 0#64⟩]) := by
    rw [hpost.1, hst.1, hprices.1]
    simp only [List.map_cons, List.map_nil, DW.v, hz, hone, had, hlow_eq, hhigh_eq, Dg.zero,
      show w64 0 = 0#64 from rfl, show w64 1 = 1#64 from rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hta, htaEq, hptag]
  · rw [← htb, htbEq, hk2]; rfl
  · rw [← htc]; rw [hz] at htcPos; exact htcPos
  · rw [← htc]; exact htcSmall rfl
  · rw [← haa, haaEq, hk5]; rfl
  · rw [← had]; exact hadSmall rfl
  · rw [← hra, hraEq, hrtag]
  · have := hfeedEq rfl; rw [hfeed, hfh.1, hauth] at this
    simpa only [DW.v, hatag, hrb, hz, show w64 0 = 0#64 from rfl] using this
  · have := hnameEq rfl; rw [hname, hnh.1] at this
    simp only [List.map_cons, List.map_nil] at this
    rw [hrule, hfeed, hmkt] at this
    simpa only [DW.v, hz, Dg.zero, show w64 0 = 0#64 from rfl] using this
  · have := htermsEq rfl; rw [hth.1, ht, hname] at this; exact this
  · have := hpreEq rfl; rw [hpre2.1, hpre1.1] at this
    simpa only [DW.v, had, hz, Dg.zero, show w64 0 = 0#64 from rfl] using this
  · rw [← hrc, ← hsl]; exact hopensLe
  · rw [← hsl, ← htd]; exact hslLt
  · rw [hfeed] at hnr; exact hnr
  · rw [hhm, hfeed] at hdist; exact hdist
  · rw [← hrb]; exact hruleSl
  · rw [hhm, hfeed, hauth, hrb, hab, hac] at htxEq; exact htxEq
  · rw [hpost_eq, had, hz] at hpaid; exact hpaid

theorem expireClose_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 10 9 "expire_close" expireClose) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨hterms, hprices, htot⟩ := expireInputs hv
  show SemBWP m sponge _ v _ true _ e expireClose (fun r _ _ =>
    ExpireRows H m (dgAt cs 0) (v r.id) 10 i (dgAt cs 4) (cs.getD 8 0#64))
  rw [← hterms, ← hprices, ← htot, ← hi]
  unfold expireClose lit
  bstep z hz
  bstep one hone
  gread 8 t ht
  gread 12 a ha
  bstep _tot htotEq
  bfrag MarginPlan.marketPtr_bwp (by vlt) with mp hmp
  bstep mp2 hmp2
  bfrag readD_bwp (by vlt) with exp hexp
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hsame⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with st hst
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hpost
  refine (finish_bwp (by dlt) (by vlt) (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ hpaid
  have htc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have hab : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have had : v a.d.id = (recAt m (w64 12)).d := congrArg Dg.d ha
  have hmp2_eq : v mp2.id = w64 26 + ((recAt m (w64 12)).b <<< (2 : Nat)) := by
    rw [hmp2, hmp, hab]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, w64, BitVec.toNat_ofNat,
      show (2 : UInt8).toNat = 2 from rfl]
    omega
  refine ExpireRows.close ?_ ?_ ?_
  · rw [htotEq, htc]
  · have := hsame rfl; rw [hexp, hmp2_eq] at this; exact this
  · dsimp only
    have hpost_eq : post.v v = H (H ((dwAt 2).v v) ⟨(recAt m (w64 12)).d, 1#64, 0#64, 0#64⟩) ((dwAt 6).v v) := by
      rw [hpost.1, hst.1]; simp only [DW.v, had, hone, hz, show w64 1 = 1#64 from rfl, show w64 0 = 0#64 from rfl]
    rw [hpost_eq, had, hz] at hpaid; exact hpaid

theorem expireRow_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 9 9 "expire_row" expireRow) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i _ cs _ v e hi _ hv
  obtain ⟨hterms, hprices, htot⟩ := expireInputs hv
  show SemBWP m sponge _ v _ true _ e expireRow (fun r _ _ =>
    ExpireRows H m (dgAt cs 0) (v r.id) 9 i (dgAt cs 4) (cs.getD 8 0#64))
  rw [← hterms, ← hprices, ← htot, ← hi]
  unfold expireRow lit
  dsimp only
  bstep z hz
  gread 8 t ht
  bstep prPair hprPair
  bstep j hj
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with total' htotal'
  gle htotLe
  refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
  intro prod _ _ _ ⟨_, ⟨_, _⟩, plo, phi⟩
  refine (checkDiv_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro _ _ _ _ ⟨_, _, hdiv⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro prices' _ _ _ ⟨_, ⟨_, _, _, _⟩, hprices'⟩
  bstep ltB hltB
  bstep k9 h9
  bstep k10 h10
  bstep go hgo
  bstep ptr' hptr'
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hgo, hltB, maskOf_getLsbD_zero, h9, h10] at c
  have htbb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have htcc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have htot_add : v total'.id = v 10 + v prPair.1.id := by
    apply BitVec.eq_of_toNat_eq
    dsimp only at htotal'
    rw [BitVec.toNat_add, htotal', Nat.mod_eq_of_lt]
    have := (v total'.id).isLt; omega
  have htot_noov : (v 10).toNat + (v prPair.1.id).toNat < 2^64 := by
    dsimp only at htotal'
    have := (v total'.id).isLt; omega
  have htot_le' : (v 10 + v prPair.1.id).toNat ≤ (recAt m (w64 8)).c.toNat := by
    rw [← htot_add, ← htcc]; exact htotLe
  have hfloor' : (v 10 + v prPair.1.id).toNat = ((v 0 + 1#64).toNat * (recAt m (w64 8)).c.toNat) / (recAt m (w64 8)).b.toNat := by
    have hpr_eq : readWide v prod = (v j.id).toNat * (v t.c.id).toNat := by
      unfold readWide; rw [plo, phi, product]
    rw [hpr_eq, hj, htcc, htbb] at hdiv
    rw [← htot_add, ← hdiv]
  refine ExpireRows.row (v prPair.1.id) htot_noov htot_le' hfloor' ?_
  have hpr'_eq : prices'.v v = H ((dwAt 6).v v) ⟨v 0, v prPair.1.id, 0#64, 0#64⟩ := by
    rw [(hprices' rfl).1]; simp only [DW.v, hz, show w64 0 = 0#64 from rfl]
  by_cases hmore : (v j.id).toNat < (v t.b.id).toNat
  · have hmore_b : decide ((v j.id).toNat < (v t.b.id).toNat) = true := decide_eq_true hmore
    rw [hmore_b, ite_eq_left rfl] at c
    change ExpireRows H m ((dwAt 2).v v) (v r.id) 9 (v j.id) (prices'.v v) (v total'.id) at c
    have hmore' : (v 0 + 1#64).toNat < (recAt m (w64 8)).b.toNat := by rw [← hj, ← htbb]; exact hmore
    dsimp only
    rw [ite_eq_left hmore']
    rw [hj, hpr'_eq, htot_add] at c
    exact c
  · have hmore_b : decide ((v j.id).toNat < (v t.b.id).toNat) = false := decide_eq_false hmore
    rw [hmore_b, ite_eq_right (by decide)] at c
    change ExpireRows H m ((dwAt 2).v v) (v r.id) 10 (v j.id) (prices'.v v) (v total'.id) at c
    have hmore' : ¬ (v 0 + 1#64).toNat < (recAt m (w64 8)).b.toNat := by rw [← hj, ← htbb]; exact hmore
    dsimp only
    rw [ite_eq_right hmore']
    rw [hj, hpr'_eq, htot_add] at c
    exact c

theorem expireEntry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 8 8 "expire_entry" expireEntry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre, hterms⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e expireEntry (fun r _ _ =>
    ExpireAccepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre, ← hterms]
  unfold expireEntry next lit
  dsimp only
  bstep z hz
  gread 8 t ht
  gread 12 a ha
  bstep tag htag
  bstep _ta htaEq
  bstep k2 hk2
  gle hbMin
  bstep k16 hk16
  gle hbMax
  bstep _tcPos htcPos
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, htcSmall⟩
  gread 10 name hname
  bfrag hashD_bwp hs (by dlt) (by dlt) with hcomb hcomb_
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsSame⟩
  bstep k6 hk6
  bstep _aa haaEq
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_, hadSmall⟩
  gread 2 place hplace
  gle hdlLe
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre1 hpre1
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre2 hpre2
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreSame⟩
  refine (MarginPlan.check_bwp hs).step ?_
  intro plan _ _ _ ⟨_, ⟨_, _, _, _⟩, hplan⟩
  bstep _abLt habLt
  bfrag MarginPlan.marketPtr_bwp (by vlt) with mp hmp
  refine MarginPlan.home_bwp.step ?_
  intro hm _ _ _ ⟨_, ⟨_, _, _, _⟩, hhm⟩
  bfrag readD_bwp (by vlt) with mkt hmkt
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hhomeEq⟩
  bstep p64 hp64
  bstep k9 h9
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h9] at c
  have hta : v t.a.id = (recAt m (w64 8)).a := congrArg Dg.a ht
  have htb : v t.b.id = (recAt m (w64 8)).b := congrArg Dg.b ht
  have htc : v t.c.id = (recAt m (w64 8)).c := congrArg Dg.c ht
  have htd : v t.d.id = (recAt m (w64 8)).d := congrArg Dg.d ht
  have haa : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  have hab : v a.b.id = (recAt m (w64 12)).b := congrArg Dg.b ha
  have had : v a.d.id = (recAt m (w64 12)).d := congrArg Dg.d ha
  have hsl : v place.b.id = (recAt m (w64 2)).b := congrArg Dg.b hplace
  have hpb : v plan.b.id = (recAt m (w64 18)).b := congrArg Dg.b hplan.1
  change ExpireRows H m ((dwAt 6).v v) (v r.id) 9 (v z.id) ⟨v z.id, v z.id, v z.id, v z.id⟩ (v z.id) at c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hta, htaEq, htag]
  · rw [← htb]; rw [hk2] at hbMin; exact hbMin
  · rw [← htb]; rw [hk16] at hbMax; exact hbMax
  · rw [← htc]; rw [hz] at htcPos; exact htcPos
  · rw [← htc]; exact htcSmall rfl
  · have := htermsSame rfl; rw [hcomb_.1, ht, hname] at this; exact this
  · rw [← haa, haaEq, hk6]; rfl
  · rw [← had]; exact hadSmall rfl
  · rw [← htd, ← hsl]; exact hdlLe
  · have := hpreSame rfl; rw [hpre2.1, hpre1.1] at this
    simpa only [DW.v, had, hz, Dg.zero, show w64 0 = 0#64 from rfl] using this
  · rw [hplan.1] at hplan; exact hplan
  · rw [← hab, ← hpb]; exact habLt
  · have := hhomeEq rfl; rw [hhm, hmkt, hmp, hab] at this
    rw [show (2 : UInt8).toNat = 2 from rfl] at this
    simpa only [show w64 24 + ((recAt m (w64 12)).b <<< (2 : Nat)) = ((recAt m (w64 12)).b <<< (2 : Nat)) + 24#64 from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, w64]; omega] using this
  · rw [hz] at c; exact c

theorem dispatch_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "dispatch" dispatch) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m _ _ cs _ v e _ _ hv
  obtain ⟨hpre, hterms⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e dispatch (fun r _ _ =>
    Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← hpre, ← hterms]
  unfold dispatch lit
  bstep z hz
  gread 12 a ha
  bstep k4 hk4
  bstep isObs hisObs
  bstep k5 hk5
  bstep isPub hisPub
  bstep k6 hk6
  bstep isExp hisExp
  bstep r5 hr5
  bstep r7 hr7
  bstep r8 hr8
  bstep r6 hr6
  bstep id2 hid2
  bstep id1 hid1
  bstep id hid
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> vlt
  intro r _ _ _ ⟨_, _, call, _⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hid, hid1, hid2, hisObs, hisPub, hisExp, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero,
      hk4, hk5, hk6, hr5, hr7, hr8, hr6] at c
  have haa : v a.a.id = (recAt m (w64 12)).a := congrArg Dg.a ha
  by_cases h4 : (recAt m (w64 12)).a = 4#64
  · have h4' : decide (v a.a.id = w64 4) = true := decide_eq_true (by rw [haa]; exact h4)
    rw [h4', ite_eq_left rfl] at c
    change MarginPlan.ObserveAccepted H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) at c
    exact Or.inl ⟨h4, c⟩
  · have h4' : decide (v a.a.id = w64 4) = false := decide_eq_false (by rw [haa]; exact h4)
    rw [h4', ite_eq_right (by decide)] at c
    by_cases h5 : (recAt m (w64 12)).a = 5#64
    · have h5' : decide (v a.a.id = w64 5) = true := decide_eq_true (by rw [haa]; exact h5)
      rw [h5', ite_eq_left rfl] at c
      change ResolveAccepted H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) at c
      exact Or.inr (Or.inl ⟨h5, c⟩)
    · have h5' : decide (v a.a.id = w64 5) = false := decide_eq_false (by rw [haa]; exact h5)
      rw [h5', ite_eq_right (by decide)] at c
      by_cases h6 : (recAt m (w64 12)).a = 6#64
      · have h6' : decide (v a.a.id = w64 6) = true := decide_eq_true (by rw [haa]; exact h6)
        rw [h6', ite_eq_left rfl] at c
        change ExpireAccepted H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) at c
        exact Or.inr (Or.inr (Or.inl ⟨h6, c⟩))
      · have h6' : decide (v a.a.id = w64 6) = false := decide_eq_false (by rw [haa]; exact h6)
        rw [h6', ite_eq_right (by decide)] at c
        change BearerAccepted H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) at c
        exact Or.inr (Or.inr (Or.inr ⟨h4, h5, h6, c⟩))

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book, program, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dispatch_region H
    · exact row_region hs
    · exact account_region hs
    · exact cells_region hs
    · exact close_region hs
    · exact observe_region hs
    · exact entry_region hs
    · exact resolve_region hs
    · exact expireEntry_region hs
    · exact expireRow_region hs
    · exact expireClose_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms dispatch_region row_region account_region cells_region close_region
  observe_region entry_region resolve_region expireEntry_region expireRow_region expireClose_region sound

end PanZk.Zkvm.GeneralVenueBook.Partition
