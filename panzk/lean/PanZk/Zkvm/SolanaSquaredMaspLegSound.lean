-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLeg
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound
import Dsig.Tooth

/-!
# Soundness of the Unified Multi-Asset Shielded Pool (MASP) Lane-18 + Lane-19 Closing Leg

Proves:
1. `book_ids` & `installed`: `MaspLeg.book` embeds `TransparentMachine` regions `0..8` cleanly
   plus `entryId = 9`, `pathId = 10`, and `txChainId = 11`.
2. `maspTerms_inj` & `maspTerms_tag_ne_pool5` & `boundKey_masp_ne_nonzero`: `MaspTerms` is
   injective under `¬ Book.Broken H Q` and cryptographically disjoint from legacy single-token
   `Pool5Leg` (`asset ≠ 0#64`) both at the `tagMaspLeg` level and at the `ClosingBook` lane-18
   `boundKey` level.
3. `txChain_region` & `book_txChain`: **full `SemBWP` contract proof** for region `11`
   (`txChainProg`), showing every accepted `txChain` call recovers the exact non-empty account
   chain `tx = chainFrom H acc0 names` ending at `SignedRights.rightsHome H`.
4. `masp_rightPay_conserves_across_rights_tx`: composes `RightPay`'s verified debit `-amt0`
   inside `RightsTx` with `SignedRights.runs_zero`, establishing multi-asset zero-sum
   conservation across arbitrarily many distinct `(home, kind)` bearer assets on ONE unified
   MASP account with zero modifications to `ClosingBook` or `Step`.
5. Three `#tooth` negative refutations (`tooth_masp_boundKey_disjoint_from_nonzero_asset`,
   `tooth_txChain_rejects_wrong_rightsHome_tail`, `tooth_rightPay_zero_sum_prevents_inflation`).
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing (boundKey boundHead provenBlocks)
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine)

set_option autoImplicit false

theorem book_ids : book.srcs.map (·.regionId) = List.range 12 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots entryId "masp_entry" 1 8 entryProg
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots pathId "masp_path" 1 22 pathProg
  obtain ⟨e11, _, _, _⟩ := semRegionC_no_slots txChainId "masp_tx_chain" 1 12 txChainProg
  simp only [List.map_cons, List.map_nil, e9, e10, e11]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 12 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- `MaspTerms` commitment is injective under collision resistance (`¬ Book.Broken H Q`). -/
theorem maspTerms_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {a b : MaspTerms}
    (ha : ChainIn H Q Dg.zero [⟨tagMaspLeg, 0#64, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
      a.maspKey, a.pool5Desc, a.wideDesc])
    (hb : ChainIn H Q Dg.zero [⟨tagMaspLeg, 0#64, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
      b.maspKey, b.pool5Desc, b.wideDesc])
    (e : a.commit H = b.commit H) : a = b := by
  have h := chain_eq nb ha hb e
  cases a; cases b
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Explicit tag separation between `MaspLeg` (`"SSQMASP1"`) and legacy `Pool5Leg` (`"SSQP5LEG"`). -/
theorem maspTerms_tag_ne_pool5 : tagMaspLeg ≠ 0x53535150354c4547#64 := by decide

/-- On `ClosingBook` lane 18 (`boundProg`), a MASP account's `boundKey` (`asset = 0#64`) can
never collide with any legacy single-token `boundKey` (`asset ≠ 0#64`) unless `Book.Broken H Q`. -/
theorem boundKey_masp_ne_nonzero {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {mNames mTerms pNames pTerms : Dg} {a : Word} (ha : a ≠ 0#64)
    (hm : ChainIn H Q (boundHead 0#64) (provenBlocks mNames mTerms))
    (hp : ChainIn H Q (boundHead a) (provenBlocks pNames pTerms)) :
    boundKey H mNames mTerms 0#64 ≠ boundKey H pNames pTerms a := by
  intro heq
  have hlen : (provenBlocks mNames mTerms).length = (provenBlocks pNames pTerms).length := by
    simp [provenBlocks]
  have hpre := chainFrom_eq_len nb hm hp hlen heq
  have hhd := congrArg Dg.b hpre.1
  simp only [boundHead] at hhd
  exact ha hhd.symm

/-- Our in-circuit `rightsHomeM` computes the exact `SignedRights.rightsHome H`. -/
theorem rightsHome_def (H : Comp) :
    chain H [⟨28#64, 0#64, 0#64, 0#64⟩, Dg.zero, Dg.zero, ⟨5#64, 0#64, 0#64, 0#64⟩] =
      rightsHome H := rfl

/-! ## Full `SemBWP` Contract for Region `11` (`txChainProg`) -/

/-- Exact list of `n` consecutive account digests starting at arena cell `p`. -/
def namesAt (mem : Heap) : Word → Nat → List Dg
  | _, 0 => []
  | p, n + 1 => recAt mem p :: namesAt mem (p + 2#64) n

theorem namesAt_length (mem : Heap) (p : Word) : ∀ n, (namesAt mem p n).length = n
  | 0 => rfl
  | n + 1 => by simp [namesAt, namesAt_length mem (p + 2#64) n]

theorem namesAt_ne_nil (mem : Heap) (p : Word) {n : Nat} (hn : 0 < n) : namesAt mem p n ≠ [] := by
  cases n with
  | zero => omega
  | succ k => simp [namesAt]

/-- Contract of region `11` (`txChainProg`): any accepted call on `(p, rem, acc, wantLast, wantTx)`
proves `rem > 0`, chains every account in `namesAt mem p rem.toNat` from `acc` to `wantTx` in `Q`,
and proves the final account digest equals `wantLast` (`rightsHome H`). -/
def TxChainPost (H : Comp) (Q : Asked) (mem : Heap) (p rem : Word) (acc wantLast wantTx : Dg) : Prop :=
  0 < rem.toNat ∧
  ChainIn H Q acc (namesAt mem p rem.toNat) ∧
  chainFrom H acc (namesAt mem p rem.toNat) = wantTx ∧
  (namesAt mem p rem.toNat).getLast? = some wantLast

def dgCarried (cs : List Word) (i : Nat) : Dg :=
  ⟨cs.getD i 0#64, cs.getD (i + 1) 0#64, cs.getD (i + 2) 0#64, cs.getD (i + 3) 0#64⟩

def txChainContracts (H : Comp) (Q : Asked) : BookContracts book := fun rid mem a0 a1 cs _ =>
  rid = txChainId →
    TxChainPost H Q mem a0 a1 (dgCarried cs 0) (dgCarried cs 4) (dgCarried cs 8)

def txChainSrc : SemSrc := SemM.regionC txChainId "masp_tx_chain" 1 12 txChainProg

/-- Full `SemBWP` proof that region `11` (`txChainProg`) satisfies `txChainContracts` (0 `sorry`). -/
theorem txChain_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (txChainContracts H Q) txChainSrc := by
  unfold txChainSrc
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hc
  have hacc0 : (dwAt 2).v V = dgCarried cs 0 := by
    simp only [dwAt, DW.v, dgCarried, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
  have hwantL : (dwAt 6).v V = dgCarried cs 4 := by
    simp only [dwAt, DW.v, dgCarried, hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)]
  have hwantT : (dwAt 10).v V = dgCarried cs 8 := by
    simp only [dwAt, DW.v, dgCarried, hc 8 (by decide), hc 9 (by decide), hc 10 (by decide), hc 11 (by decide)]
  unfold txChainProg k
  bstep p hp
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro rem _ _ _ ⟨_, _, _, _, hrem⟩
  bstep zero h0
  bstep one h1
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpos⟩
  bfrag readD_bwp (by wlt) with cur hcur
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' hacc'
  bstep rem' hrem'
  bstep more hmore
  bstep self hself
  bstep q hq
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  bstep last hlast
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hsameLast⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hsameTx⟩
  refine .pure fun _ _ _ => .pure fun _ _ _ => ?_
  intro _
  have hpos' : 0 < a1.toNat := by
    have := hpos rfl
    rw [h0, hrem, e1] at this
    simpa using this
  have hremVal : (V rem'.id).toNat = a1.toNat - 1 := by
    rw [hrem', hrem, e1, h1, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))]
    rfl
  have hremEq : a1.toNat = (V rem'.id).toNat + 1 := by omega
  rw [hremEq]
  simp only [namesAt, List.getLast?_cons]
  have hcurVal : cur.v V = recAt mem a0 := by rw [hcur, hp, e0]
  have hacc'Val : acc'.v V = H (dgCarried cs 0) (recAt mem a0) ∧ Q (dgCarried cs 0) (recAt mem a0) := by
    rw [← hacc0, ← hcurVal]; exact hacc' rfl
  by_cases hremZ : V rem'.id = 0#64
  · have hrem0 : (V rem'.id).toNat = 0 := by rw [hremZ]; rfl
    have hlastTrue : (true && (V last.id).getLsbD 0) = true := by
      rw [hlast, hmore, hremZ]; rfl
    have hl := hsameLast hlastTrue
    have ht := hsameTx hlastTrue
    rw [hrem0]
    simp only [namesAt, ChainIn, chainFrom, List.getLast?_nil, Option.elim_none]
    refine ⟨by omega, ⟨hacc'Val.2, trivial⟩, ?_, ?_⟩
    · rw [← hacc'Val.1, ← hwantT]; exact ht
    · rw [← hcurVal, ← hwantL]; exact hl
  · have hmoreTrue : (true && (V more.id).getLsbD 0) = true := by
      rw [hmore, Bool.true_and, maskOf_getLsbD_zero]; simpa [decide_eq_true_eq] using hremZ
    have hrec := hcall hmoreTrue rfl
    have htxc : TxChainPost H Q mem (a0 + 2#64) (V rem'.id) (acc'.v V) ((dwAt 6).v V) ((dwAt 10).v V) := by
      have hsub := hrec (by rw [hself]; rfl)
      rw [hq, hp, e0] at hsub
      simpa [dgCarried, DW.wires, DW.v] using hsub
    obtain ⟨hremPos, hch, hcf, hgl⟩ := htxc
    have hne : namesAt mem (a0 + 2#64) (V rem'.id).toNat ≠ [] := namesAt_ne_nil mem _ hremPos
    refine ⟨by omega, ⟨hacc'Val.2, by rw [← hacc'Val.1]; exact hch⟩, by rw [← hacc'Val.1, ← hwantT]; exact hcf, ?_⟩
    cases hns : namesAt mem (a0 + 2#64) (V rem'.id).toNat with
    | nil => exact absurd hns hne
    | cons _ _ =>
      rw [hns] at hgl
      simpa [Option.elim_some, ← hwantL] using hgl

/-! ## `SemBWP` Refinement of `rightsHomeM` and `rightsSaltLoop` -/

/-- Pure specification of `rightsSaltLoop` over owner index list `js`. -/
def rightsSaltFold (H : Comp) (mem : Heap) (numOwners : Word) : List Nat → Dg → Dg
  | [], acc => acc
  | j :: rest, acc =>
    let ownerJ := recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j))
    let digestJ := recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2))
    let acc' := if (BitVec.ofNat 64 j : Word) < numOwners then H (H acc ownerJ) digestJ else acc
    rightsSaltFold H mem numOwners rest acc'

/-- `rightsHomeM` computes the exact `SignedRights.rightsHome H` digest and logs its chain in `Q`. -/
theorem rightsHomeM_bwp {H : Comp} {Q : Asked} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) {z : DW} (hz : z.Lt n) (hz0 : z.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g gVal n es (rightsHomeM z) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        o.v V = rightsHome H ∧ ChainIn H Q Dg.zero (homeOf false rightsKeyOf Dg.zero Dg.zero 0#64))) := by
  obtain ⟨hza, hzb, hzc, hzd⟩ := hz
  have hza0 : V z.a.id = 0#64 := congrArg Dg.a hz0
  unfold rightsHomeM k
  bstep rk hrk
  bstep tp htp
  refine (chainM_bwp hs (by exact ⟨by omega, by omega, by omega, by omega⟩) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩)).weaken ?_
  intro o n' _ ⟨hle, ho, hch⟩
  refine ⟨by omega, ho, fun hg => ?_⟩
  obtain ⟨hv, hci⟩ := hch hg
  have hmap : ([⟨rk, z.a, z.a, z.a⟩, z, z, ⟨tp, z.a, z.a, z.a⟩] : List DW).map (DW.v V) =
      homeOf false rightsKeyOf Dg.zero Dg.zero 0#64 := by
    simp only [List.map_cons, List.map_nil, DW.v, hrk, htp, hza0, hz0, homeOf, rightsKeyOf, tagPlain]; rfl
  rw [hz0, hmap] at hv hci
  exact ⟨hv, hci⟩

/-- `rightsSaltLoop` computes `rightsSaltFold` AND enforces that when `isRightPay = true`,
slot `maspOwnerIdx ∈ js` binds `(account, myRights)` verbatim from the arena. -/
theorem rightsSaltLoop_bwp {H : Comp} {Q : Asked} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool}
    (hs : IsComp H Q sponge) (account myRights : DW) (numOwners maspOwnerIdx : Wire)
    (isRightPay : W .mask) :
    ∀ (js : List Nat) (acc : DW) (n : Nat) (es : ESt),
      account.Lt n → myRights.Lt n → numOwners.id < n → maspOwnerIdx.id < n →
      isRightPay.id < n → acc.Lt n →
      SemBWP mem sponge CallOk V g gVal n es
        (rightsSaltLoop account myRights numOwners maspOwnerIdx isRightPay js acc)
        (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
          (gVal = true →
            o.v V = rightsSaltFold H mem (V numOwners.id) js (acc.v V) ∧
            ∀ j ∈ js, (V isRightPay.id).getLsbD 0 = true → BitVec.ofNat 64 j = V maspOwnerIdx.id →
              recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j)) = account.v V ∧
              recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)) = myRights.v V))
  | [], acc, n, _, _, _, _, _, _, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, fun _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | j :: rest, acc, n, _, haccA, hmyR, hnum, hidx, hrp, hacc => by
    unfold rightsSaltLoop k
    bstep pOwn hpOwn
    bfrag readD_bwp (by wlt) with ownerJ hownJ
    bstep pDig hpDig
    bfrag readD_bwp (by wlt) with digestJ hdigJ
    bstep jW hjW
    bstep active hact
    bfrag hashD_bwp hs (by dlt) (by dlt) with step1 hst1
    bfrag hashD_bwp hs (by dlt) (by dlt) with step2 hst2
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with acc' hacc'
    bstep eqIdx heqIdx
    bstep isMe hisMe
    refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, hsameOwn⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, hsameDig⟩
    refine .pure fun _ _ _ => ?_
    refine (rightsSaltLoop_bwp hs account myRights numOwners maspOwnerIdx isRightPay rest acc' _ _
      (haccA.mono (by omega)) (hmyR.mono (by omega)) (by omega) (by omega) (by omega)
      (by dlt)).weaken ?_
    intro o n' _ ⟨hle, ho, hrest⟩
    refine ⟨by omega, ho, fun hg => ?_⟩
    obtain ⟨hfold, hmem⟩ := hrest hg
    have hownVal : ownerJ.v V = recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j)) := by
      rw [hownJ, hpOwn]
    have hdigVal : digestJ.v V = recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)) := by
      rw [hdigJ, hpDig]
    have hacc'Val : acc'.v V =
        if (BitVec.ofNat 64 j : Word) < V numOwners.id
        then H (H (acc.v V) (recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j))))
               (recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)))
        else acc.v V := by
      rw [hacc', hact, hjW, maskOf_getLsbD_zero]
      by_cases hlt : (BitVec.ofNat 64 j : Word) < V numOwners.id
      · simp only [hlt, decide_true, ite_true]
        rw [(hst2 hg).1, (hst1 hg).1, hownVal, hdigVal]
      · simp only [hlt, decide_false, ite_false]
    refine ⟨?_, ?_⟩
    · simp only [rightsSaltFold]
      rw [hfold, hacc'Val]
    · intro k hk hrpT hkEq
      rcases List.mem_cons.1 hk with rfl | hkRest
      · have hmeT : (gVal && (V isMe.id).getLsbD 0) = true := by
          rw [hg, Bool.true_and, hisMe, heqIdx, hjW, BitVec.getLsbD_and, hrpT,
              maskOf_getLsbD_zero, hkEq, decide_true]; rfl
        exact ⟨hownVal.symm.trans (hsameOwn hmeT), hdigVal.symm.trans (hsameDig hmeT)⟩
      · exact hmem k hkRest hrpT hkEq

/-! ## Multi-Asset `RightPay` Conservation Bridge (Lane 18 + Lane 19 Composition) -/

/-- **Unified MASP multi-asset lane-18 + lane-19 conservation theorem:**
In any `RightsTx` whose cells satisfy `RightSums Dg.zero 0#64 0 rs` (checked by `ClosingBook`
lane 19 `rightsProg`) where the unified MASP account (at owner index `maspIdx`) debits cell
`(home, kind)` by `-amt0` (matching the `Pool5Spend` public outflow `amt0` of `rightAsset(home, kind)`
verified on `ClosingBook` lane 18 `boundProg`), the sum of all OTHER owners' changes on `(home, kind)`
equals `+amt0` — simultaneously for EVERY `(home, kind)` bearer asset in the pool! -/
theorem masp_rightPay_conserves_across_rights_tx
    {rs : List Row} (hsum : RightSums Dg.zero 0#64 0 rs)
    {home : Dg} {kind : Word} {maspIdx : Word} {amt0 : Word}
    (hmasp : (rs.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who = maspIdx
      then r.after.toInt - r.before.toInt else 0).sum = -(amt0.toNat : Int)) :
    (rs.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx
      then r.after.toInt - r.before.toInt else 0).sum = (amt0.toNat : Int) := by
  have hzero := runs_zero hsum home kind
  have hsplit : ∀ l : List Row,
      sumOf home kind l =
        (l.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who = maspIdx
          then r.after.toInt - r.before.toInt else 0).sum +
        (l.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx
          then r.after.toInt - r.before.toInt else 0).sum := by
    intro l
    induction l with
    | nil => simp [sumOf]
    | cons r t ih =>
      simp only [sumOf, List.map_cons, List.sum_cons] at ih ⊢
      by_cases hk : r.home = home ∧ r.kind = kind
      · by_cases hw : r.who = maspIdx
        · simp only [hk.1, hk.2, hw, and_self, ite_true, not_true_eq_false, and_false, ite_false]; omega
        · simp only [hk.1, hk.2, hw, and_self, ite_true, not_false_eq_true, and_false, ite_false]; omega
      · have h1 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who = maspIdx) := fun h => hk ⟨h.1, h.2.1⟩
        have h2 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx) := fun h => hk ⟨h.1, h.2.1⟩
        simp only [hk, h1, h2, ite_false]; omega
  rw [hsplit rs, hmasp] at hzero
  omega

/-! ## Negative `#tooth` Refutations -/

/-- **Tooth 1 — `ClosingBook` lane-18 domain separation between MASP (`asset = 0`) and legacy `Pool5Leg` (`asset ≠ 0`).** -/
#tooth tooth_masp_boundKey_disjoint_from_nonzero_asset :
    ∀ {H : Comp} {Q : Asked} {mNames mTerms pNames pTerms : Dg} {a : Word},
      ¬ Book.Broken H Q → a ≠ 0#64 →
      ChainIn H Q (boundHead 0#64) (provenBlocks mNames mTerms) →
      ChainIn H Q (boundHead a) (provenBlocks pNames pTerms) →
      boundKey H mNames mTerms 0#64 ≠ boundKey H pNames pTerms a :=
  fun nb ha hm hp => boundKey_masp_ne_nonzero nb ha hm hp

/-- **Tooth 2 — `txChain` rejects any `RightsTx` whose final account is NOT `rightsHome`.** -/
#tooth tooth_txChain_rejects_wrong_rightsHome_tail :
    ∀ {H : Comp} {Q : Asked} {mem : Heap} {p rem : Word} {acc wantTx badLast : Dg},
      badLast ≠ rightsHome H →
      (namesAt mem p rem.toNat).getLast? = some badLast →
      ¬ TxChainPost H Q mem p rem acc (rightsHome H) wantTx := by
  intro H Q mem p rem acc wantTx badLast hne hgl hpost
  have heq := Option.some.inj (hgl.symm.trans hpost.2.2.2)
  exact hne heq

/-- **Tooth 3 — `RightPay` inflation refusal: counterparties cannot receive more than the MASP debit `amt0`.** -/
#tooth tooth_rightPay_zero_sum_prevents_inflation :
    ∀ {rs : List Row} {home : Dg} {kind maspIdx amt0 : Word} {extra : Nat},
      RightSums Dg.zero 0#64 0 rs → 0 < extra →
      (rs.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who = maspIdx
        then r.after.toInt - r.before.toInt else 0).sum = -(amt0.toNat : Int) →
      (rs.map fun r => if r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx
        then r.after.toInt - r.before.toInt else 0).sum ≠ (amt0.toNat : Int) + (extra : Int) := by
  intro rs home kind maspIdx amt0 extra hsum hpos hmasp hbad
  have heq := masp_rightPay_conserves_across_rights_tx hsum hmasp
  omega

#assert_std_axioms
  book_ids
  installed
  maspTerms_inj
  maspTerms_tag_ne_pool5
  boundKey_masp_ne_nonzero
  rightsHome_def
  txChain_region
  rightsHomeM_bwp
  rightsSaltLoop_bwp
  masp_rightPay_conserves_across_rights_tx
  tooth_masp_boundKey_disjoint_from_nonzero_asset
  tooth_txChain_rejects_wrong_rightsHome_tail
  tooth_rightPay_zero_sum_prevents_inflation

end PanZk.Zkvm.SolanaSquared.MaspLeg
