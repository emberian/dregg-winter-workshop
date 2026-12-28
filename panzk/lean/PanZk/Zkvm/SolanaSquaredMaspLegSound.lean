-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMaspLeg
import PanZk.Zkvm.SolanaSquaredClosing
import PanZk.Zkvm.SolanaSquaredBook.SignedRightsSound
import PanZk.Zkvm.SolanaSquaredPool5LegTable
import Dsig.Tooth

/-!
# The MASP entry and its two recursive checks

The leg has its own terms, zero sentinel, operation codes and 17 public outputs.
Region 10 uses the same path program and empty roots as the note tree in Pool5Leg.
Region 11 authenticates the account names of a RightPay transaction.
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
  simp only [List.cons.injEq, and_true, true_and] at h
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
  have hpre := Book.chainFrom_inj nb hlen hm hp heq
  have hhd : (0#64 : Word) = a := congrArg Dg.b hpre.1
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

theorem namesAt_zero (mem : Heap) (p : Word) : namesAt mem p 0 = [] := rfl

theorem namesAt_succ (mem : Heap) (p : Word) (n : Nat) :
    namesAt mem p (n + 1) = recAt mem p :: namesAt mem (p + 2#64) n := rfl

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

/-- The twelve words a call of region `11` carries are defined where its three digests are. -/
theorem carried_lt' {x y z : DW} {n : Nat} (hx : x.Lt n) (hy : y.Lt n) (hz : z.Lt n) :
    ∀ w ∈ x.wires ++ y.wires ++ z.wires, w.id < n := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  obtain ⟨_, _, _, _⟩ := hz
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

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
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (carried_lt' (x := acc') (y := dwAt 6) (z := dwAt 10) (by dlt) (by dlt) (by dlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hcall, _⟩
  bstep last hlast
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (x := cur) (y := dwAt 6) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hsameLast⟩
  refine SemBWP.step (sameD_bwp (x := acc') (y := dwAt 10) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hsameTx⟩
  refine .pure fun _ _ _ => .pure fun _ _ _ => ?_
  intro _
  have hpos' : 0 < a1.toNat := by
    have := hpos rfl
    rw [h0, hrem, e1] at this
    simpa using this
  have h1n : (V one.id).toNat = 1 := by rw [h1]; rfl
  have hremVal : (V rem'.id).toNat = a1.toNat - 1 := by
    rw [hrem', hrem, e1, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega)), h1n]
  have hremEq : a1.toNat = (V rem'.id).toNat + 1 := by omega
  have hcurVal : cur.v V = recAt mem a0 := by rw [hcur, hp.2, e0]
  have hacc'Val : acc'.v V = H (dgCarried cs 0) (recAt mem a0) ∧ Q (dgCarried cs 0) (recAt mem a0) := by
    rw [← hacc0, ← hcurVal]; exact hacc'
  have hmoreBit : (V more.id).getLsbD 0 = decide (V rem'.id ≠ 0#64) := by
    rw [hmore, maskOf_getLsbD_zero]
  have hlastBit : (V last.id).getLsbD 0 = !(V more.id).getLsbD 0 := by
    rw [hlast, BitVec.getLsbD_not]
    all_goals rfl
  show 0 < a1.toNat ∧ ChainIn H Q (dgCarried cs 0) (namesAt mem a0 a1.toNat) ∧
    chainFrom H (dgCarried cs 0) (namesAt mem a0 a1.toNat) = dgCarried cs 8 ∧
    (namesAt mem a0 a1.toNat).getLast? = some (dgCarried cs 4)
  rw [hremEq, namesAt_succ]
  by_cases hremZ : V rem'.id = 0#64
  · have hrem0 : (V rem'.id).toNat = 0 := by rw [hremZ]; rfl
    have hmoreF : (V more.id).getLsbD 0 = false := by
      rw [hmoreBit]; exact decide_eq_false (fun h => h hremZ)
    have hlastTrue : (true && (V last.id).getLsbD 0) = true := by
      rw [hlastBit, hmoreF]
      all_goals rfl
    have hl := hsameLast hlastTrue
    have ht := hsameTx hlastTrue
    rw [hrem0, namesAt_zero]
    refine ⟨by omega, ⟨hacc'Val.2, trivial⟩, ?_, ?_⟩
    · show H (dgCarried cs 0) (recAt mem a0) = dgCarried cs 8
      rw [← hacc'Val.1, ← hwantT]; exact ht
    · show some (recAt mem a0) = some (dgCarried cs 4)
      rw [← hcurVal, ← hwantL, hl]
  · have hmoreT : (V more.id).getLsbD 0 = true := by
      rw [hmoreBit]; exact decide_eq_true hremZ
    have hmoreTrue : (true && (V more.id).getLsbD 0) = true := by
      rw [hmoreT]
      all_goals rfl
    have hrec := hcall hmoreTrue rfl
    have hsub := hrec (by rw [hself]; first | rfl | decide)
    have htxc : TxChainPost H Q mem (a0 + 2#64) (V rem'.id) (acc'.v V) ((dwAt 6).v V) ((dwAt 10).v V) := by
      rw [hq, hp.2, e0] at hsub
      first
        | exact hsub
        | simpa [dgCarried, DW.wires, DW.v] using hsub
    obtain ⟨hremPos, hch, hcf, hgl⟩ := htxc
    have hne : namesAt mem (a0 + 2#64) (V rem'.id).toNat ≠ [] := namesAt_ne_nil mem _ hremPos
    refine ⟨by omega, ⟨hacc'Val.2, ?_⟩, ?_, ?_⟩
    · rw [← hacc'Val.1]; exact hch
    · show chainFrom H (H (dgCarried cs 0) (recAt mem a0)) (namesAt mem (a0 + 2#64) (V rem'.id).toNat) =
        dgCarried cs 8
      rw [← hacc'Val.1, ← hwantT]; exact hcf
    · rw [List.getLast?_cons_of_ne_nil hne, ← hwantL]; exact hgl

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
  have hza0 : V z.a.id = 0#64 := congrArg Dg.a hz0
  have ⟨_, _, _, _⟩ := hz
  unfold rightsHomeM k
  bstep rk hrk
  bstep tp htp
  refine (chainM_bwp hs [⟨rk, z.a, z.a, z.a⟩, z, z, ⟨tp, z.a, z.a, z.a⟩] (x := z) (hz.mono (by omega)) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨by wlt, by wlt, by wlt, by wlt⟩
    · exact hz.mono (by omega)
    · exact hz.mono (by omega)
    · exact ⟨by wlt, by wlt, by wlt, by wlt⟩)).weaken ?_
  intro o n' _ _ ⟨hle, ho, hch⟩
  refine ⟨by omega, ho, fun hg => ?_⟩
  obtain ⟨hv, hci⟩ := hch hg
  have hrkv : DW.v V ⟨rk, z.a, z.a, z.a⟩ = rightsKeyOf := by
    show (⟨V rk.id, V z.a.id, V z.a.id, V z.a.id⟩ : Dg) = _
    rw [hrk, hza0]
    all_goals rfl
  have htpv : DW.v V ⟨tp, z.a, z.a, z.a⟩ = ⟨tagPlain, 0#64, 0#64, 0#64⟩ := by
    show (⟨V tp.id, V z.a.id, V z.a.id, V z.a.id⟩ : Dg) = _
    rw [htp, hza0]
    all_goals rfl
  have hmap : ([⟨rk, z.a, z.a, z.a⟩, z, z, ⟨tp, z.a, z.a, z.a⟩] : List DW).map (DW.v V) =
      homeOf false rightsKeyOf Dg.zero Dg.zero 0#64 := by
    show [DW.v V ⟨rk, z.a, z.a, z.a⟩, DW.v V z, DW.v V z, DW.v V ⟨tp, z.a, z.a, z.a⟩] = _
    rw [hrkv, htpv, hz0]
    all_goals rfl
  rw [hz0, hmap] at hv hci
  exact ⟨hv, hci⟩

def pairs (mem : Heap) (num : Word) : List Nat → List Dg
  | [] => []
  | j :: js =>
    let tail := pairs mem num js
    if BitVec.ofNat 64 j < num then
      recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j)) ::
      recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)) :: tail
    else tail

/-- `rightsSaltLoop` computes `rightsSaltFold` AND enforces that when `isRightPay = true`,
slot `maspOwnerIdx ∈ js` binds `(account, myRights)` verbatim from the arena. -/
theorem rightsSaltLoop_trace {H : Comp} {Q : Asked} {sponge : SpongeRel} {CallOk : SRec → Prop}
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
            o.v V = chainFrom H (acc.v V) (pairs mem (V numOwners.id) js) ∧
            ChainIn H Q (acc.v V) (pairs mem (V numOwners.id) js) ∧
            ∀ j ∈ js, (V isRightPay.id).getLsbD 0 = true → BitVec.ofNat 64 j = V maspOwnerIdx.id →
              recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j)) = account.v V ∧
              recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)) = myRights.v V))
  | [], acc, n, _, _, _, _, _, _, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, fun _ => ⟨rfl, rfl, trivial, fun _ h => absurd h List.not_mem_nil⟩⟩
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
    refine SemBWP.step (sameD_bwp (x := ownerJ) (y := account) (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, hsameOwn⟩
    refine (sameD_bwp (x := digestJ) (y := myRights) (by dlt) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, hsameDig⟩
    refine (rightsSaltLoop_trace hs account myRights numOwners maspOwnerIdx isRightPay rest acc' _ _
      (haccA.mono (by omega)) (hmyR.mono (by omega)) (by omega) (by omega) (by omega)
      (by dlt)).weaken ?_
    intro o n' _ _ ⟨hle, ho, hrest⟩
    refine ⟨by omega, ho, fun hg => ?_⟩
    obtain ⟨hfold, hv, hci, hmem⟩ := hrest hg
    have hownVal : ownerJ.v V = recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j)) := by
      rw [hownJ hg, hpOwn]
    have hdigVal : digestJ.v V = recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)) := by
      rw [hdigJ hg, hpDig]
    have hacc'Val : acc'.v V =
        if (BitVec.ofNat 64 j : Word) < V numOwners.id
        then H (H (acc.v V) (recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j))))
               (recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * j + 2)))
        else acc.v V := by
      rw [hacc', hact, hjW, maskOf_getLsbD_zero]
      by_cases hlt : (BitVec.ofNat 64 j : Word) < V numOwners.id
      · have hd : decide ((BitVec.ofNat 64 j : Word).toNat < (V numOwners.id).toNat) = true :=
          decide_eq_true (BitVec.lt_def.1 hlt)
        rw [ite_eq_left hd, ite_eq_left hlt, (hst2 hg).1, (hst1 hg).1, hownVal, hdigVal]
      · have hd : ¬ (decide ((BitVec.ofNat 64 j : Word).toNat < (V numOwners.id).toNat) = true) :=
          fun h => hlt (BitVec.lt_def.2 (of_decide_eq_true h))
        rw [ite_eq_right hd, ite_eq_right hlt]
    have trace : o.v V = chainFrom H (acc.v V) (pairs mem (V numOwners.id) (j :: rest)) ∧
        ChainIn H Q (acc.v V) (pairs mem (V numOwners.id) (j :: rest)) := by
      rw [hacc'Val] at hv hci
      unfold pairs
      split <;> rename_i hj
      · rw [ite_eq_left hj] at hv hci
        have q1 := (hst1 hg).2
        have q2 := (hst2 hg).2
        rw [hownVal] at q1
        rw [(hst1 hg).1, hownVal, hdigVal] at q2
        exact ⟨hv, q1, q2, hci⟩
      · rw [ite_eq_right hj] at hv hci
        exact ⟨hv, hci⟩
    refine ⟨?_, trace.1, trace.2, ?_⟩
    · rw [hfold, hacc'Val]
      all_goals rfl
    · intro i hi hrpT hiEq
      rcases List.mem_cons.1 hi with rfl | hiRest
      · have heqBit : (V eqIdx.id).getLsbD 0 = true := by
          rw [heqIdx, maskOf_getLsbD_zero, hjW]; exact decide_eq_true hiEq
        have hmeBit : (V isMe.id).getLsbD 0 = true := by
          rw [hisMe, BitVec.getLsbD_and, hrpT, heqBit]
          all_goals rfl
        have hmeT : (gVal && (V isMe.id).getLsbD 0) = true := by
          rw [hg, hmeBit]
          all_goals rfl
        exact ⟨hownVal.symm.trans (hsameOwn hmeT), hdigVal.symm.trans (hsameDig hmeT)⟩
      · exact hmem i hiRest hrpT hiEq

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
  | js, acc, n, es, ha, hm, hn, hi, hr, hc => by
    refine (rightsSaltLoop_trace hs account myRights numOwners maspOwnerIdx isRightPay js acc n es ha hm hn hi hr hc).weaken ?_
    intro o n' _ _ ⟨h, hl, ho⟩
    exact ⟨h, hl, fun hg => ⟨(ho hg).1, (ho hg).2.2.2⟩⟩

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
        · have h1 : r.home = home ∧ r.kind = kind ∧ r.who = maspIdx := ⟨hk.1, hk.2, hw⟩
          have h2 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx) := fun h => h.2.2 hw
          rw [ite_eq_left hk, ite_eq_left h1, ite_eq_right h2]; omega
        · have h1 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who = maspIdx) := fun h => hw h.2.2
          have h2 : r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx := ⟨hk.1, hk.2, hw⟩
          rw [ite_eq_left hk, ite_eq_right h1, ite_eq_left h2]; omega
      · have h1 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who = maspIdx) := fun h => hk ⟨h.1, h.2.1⟩
        have h2 : ¬ (r.home = home ∧ r.kind = kind ∧ r.who ≠ maspIdx) := fun h => hk ⟨h.1, h.2.1⟩
        rw [ite_eq_right hk, ite_eq_right h1, ite_eq_right h2]; omega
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


open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SortedGapNft
open PanZk.Pool.GlobalNullifiers
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option exponentiation.threshold 512

section Calls

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def pathChecks (P : Permutation) : BookContracts book :=
  fun i => if i = pathId then Pool5Leg.Checked P else fun _ _ _ _ _ => True

/-- A shared, canonical list of siblings opens the old root and computes the new one.
The source name changes, the operations and the recursive contract do not. -/
theorem path_region (hp : IsPerm P sponge) :
    RegionSatisfiesContract book sponge (pathChecks P) (SemM.regionC pathId "masp_path" 1 22 pathProg) := by
  have h := Pool5Leg.path_region hp
  rw [SemM.regionC_eq_regionCF] at h ⊢
  exact h

private theorem records_at {i : Nat} {name : String} {nc : Nat} {prog : SemM Wire}
    {checks : BookContracts book} (_hi : i < 12)
    (src : book.srcs[i]? = some (SemM.regionC i name 1 nc prog))
    (here : RegionSatisfiesContract book sponge checks (SemM.regionC i name 1 nc prog))
    (away : ∀ j, j ≠ i → ∀ m a b cs ret, checks j m a b cs ret) :
    ∀ r, BookSem book mem sponge r → ContractCallOk checks mem r := by
  have bounded : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
    intro src hm
    have l := List.mem_map_of_mem (f := fun x : SemSrc => x.regionId) hm
    rw [book_ids, List.mem_range] at l
    omega
  refine prove_sembook_all_records book bounded sponge checks ?_ mem
  intro s m
  by_cases h : s.regionId = i
  · rw [(has_of book 12 (by decide) book_ids i _ src).3 s m (by rw [h])]
    exact here
  · intro _ _ _ _ _ _ _ _ _
    exact away _ h _ _ _ _ _

theorem book_path (hp : IsPerm P sponge) : Pool5Leg.PathCallsChecked P mem (BookSem book mem sponge) := by
  intro r run id ok
  have h := records_at (i := pathId) (by decide) rfl (path_region hp)
    (fun j ne => by simp [pathChecks, ne]) r run ok
  rw [id] at h
  exact h

def TxCalls (H : Comp) (Q : Asked) (mem : Heap) (C : SRec → Prop) : Prop :=
  ∀ r, C r → ContractCallOk (txChainContracts H Q) mem r

theorem book_tx (hs : IsComp H Q sponge) : TxCalls H Q mem (BookSem book mem sponge) :=
  records_at (i := txChainId) (by decide) rfl (txChain_region hs)
    (fun _ ne _ _ _ _ _ eq => absurd eq ne)

def home (mem : Heap) := recAt mem (BitVec.ofNat 64 rightsAt)
def kind (mem : Heap) := (mem (BitVec.ofNat 64 (rightsAt + 2))).1
def number (mem : Heap) := (mem (BitVec.ofNat 64 (rightsAt + 2))).2
def owners (mem : Heap) := (mem (BitVec.ofNat 64 (rightsAt + 3))).1
def ownerIdx (mem : Heap) := (mem (BitVec.ofNat 64 (rightsAt + 3))).2
def nameCount (mem : Heap) := (mem (BitVec.ofNat 64 (rightsAt + 4))).1
def debit (mem : Heap) : List Dg := [home mem, ⟨kind mem, 0#64 - (mem 8#64).1, 0#64, 0#64⟩]
def record (mem : Heap) := recordHead (number mem) :: pairs mem (owners mem) (List.range maxRightsOwners)
def asset (P : Permutation) (mem : Heap) : Word :=
  if (mem 7#64).1 = 3#64 then (rightVk P (home mem) (kind mem)).a else 0#64

/-- The precise queried blocks needed to match the separate rights book. -/
structure RightPayment (H : Comp) (Q : Asked) (mem : Heap) : Prop where
  few : (owners mem).toNat ≤ maxRightsOwners
  idx : (ownerIdx mem).toNat < (owners mem).toNat
  names : (nameCount mem).toNat ≤ maxRightsNames
  mine : recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * (ownerIdx mem).toNat)) = recAt mem 2#64 ∧
    recAt mem (BitVec.ofNat 64 (rightsPairsAt + 4 * (ownerIdx mem).toNat + 2)) = chain H (debit mem)
  debitIn : ChainIn H Q Dg.zero (debit mem)
  saltIn : ChainIn H Q Dg.zero (record mem)
  asked : Q (chain H (record mem)) Dg.zero
  start : Q Dg.zero (H (chain H (record mem)) Dg.zero)
  accounts : TxChainPost H Q mem (BitVec.ofNat 64 rightsNamesAt) (nameCount mem)
    (H Dg.zero (H (chain H (record mem)) Dg.zero)) (rightsHome H) (recAt mem 0#64)

set_option maxHeartbeats 3000000 in
theorem rightsM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (calls : TxCalls H Q mem C)
    {tx account : DW} {amt zero : Wire} {rp : W .mask}
    (ht : tx.Lt n) (ha : account.Lt n) (hm : amt.id < n) (hr : rp.id < n) (hz : zero.id < n)
    (et : tx.v V = recAt mem 0#64) (ea : account.v V = recAt mem 2#64)
    (em : V amt.id = (mem 8#64).1) (er : (V rp.id).getLsbD 0 = decide ((mem 7#64).1 = 3#64))
    (ez : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (rightsM tx account amt rp zero)
      (fun a m _ => n ≤ m ∧ a.Lt m ∧ a.v V = ⟨asset P mem, 0#64, 0#64, 0#64⟩ ∧
        ((mem 7#64).1 = 3#64 → RightPayment H Q mem)) := by
  unfold rightsM k
  dsimp only
  let z : DW := ⟨zero, zero, zero, zero⟩
  have zl : z.Lt n := ⟨hz, hz, hz, hz⟩
  have zv : z.v V = Dg.zero := by simp [z, DW.v, ez, Dg.zero]
  bstep pH epH
  bfrag readD_bwp (by omega) with h eh
  bstep pK epK
  bstep kn ekn
  bstep pO epO
  bstep oi eoi
  bstep pN epN
  bstep nr enr
  refine (rightVkM_bwp hp (by dlt) (by omega) (by omega) ez).step ?_
  intro vk _ _ _ ⟨_, vl, ev⟩
  have ⟨_, _, _, _⟩ := vl
  bstep a eva
  bstep neg eneg
  bfrag chainM_bwp hs _ (zl.mono (by omega)) (by dall) with mine emine
  bstep k26 e26
  bfrag hashD_bwp hs (zl.mono (by omega)) (by dlt) with head ehead
  refine (rightsSaltLoop_trace hs account mine oi.1 oi.2 rp (List.range maxRightsOwners)
    head _ _ (ha.mono (by omega)) (by dlt) (by omega) (by omega) (by omega) (by dlt)).step ?_
  intro salt _ _ _ ⟨_, sl, esalt⟩
  refine (rightsHomeM_bwp hs (zl.mono (by omega)) zv).step ?_
  intro rh _ _ _ ⟨_, rhl, erh⟩
  bfrag hashD_bwp hs (sl.mono (by omega)) (zl.mono (by omega)) with due edue
  bfrag chainM_bwp hs _ (zl.mono (by omega)) (by dall) with start estart
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ _
  bstep maxO emaxO
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, few⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, idx⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ _
  bstep maxN emaxN
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, names⟩
  bstep rid erid
  bstep base ebase
  refine (bwp_callW (by omega) (by omega) (by omega) (carried_lt' (x := start)
    (y := rh) (z := tx) (by dlt) (rhl.mono (by omega)) (ht.mono (by omega)))).step ?_
  intro _ _ _ _ ⟨_, _, call, _⟩
  refine .pure fun _ _ _ => .pure fun _ _ _ => ?_
  have he : h.v V = home mem := by rw [eh, epH]; rfl
  dsimp only [W.toConsPtr] at ekn eoi enr
  rw [epK] at ekn
  rw [epO] at eoi
  rw [epN] at enr
  have ek : V kn.1.id = kind mem := ekn.1
  have en : V kn.2.id = number mem := ekn.2
  have eo : V oi.1.id = owners mem := eoi.1
  have ei : V oi.2.id = ownerIdx mem := eoi.2
  have ec : V nr.1.id = nameCount mem := enr.1
  refine ⟨by omega, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_, fun hop => ?_⟩
  · rw [he, ek] at ev
    have evk := congrArg Dg.a ev
    simp only [DW.v] at evk
    simp only [DW.v, eva, er, evk, ez, asset, decide_eq_true_eq]
  have on : (true && (V rp.id).getLsbD 0) = true := by simp [er, hop]
  have le : (owners mem).toNat ≤ maxRightsOwners := by simpa [eo, emaxO, maxRightsOwners] using few on
  have lt : (ownerIdx mem).toNat < (owners mem).toNat := by simpa [ei, eo] using idx on
  have dm : ([h, ⟨kn.1, neg, zero, zero⟩] : List DW).map (DW.v V) = debit mem := by
    have de : DW.v V ⟨kn.1, neg, zero, zero⟩ = ⟨kind mem, 0#64 - (mem 8#64).1, 0#64, 0#64⟩ := by
      simp only [DW.v, ek, eneg, ez, em]
    simp only [List.map_cons, List.map_nil, he, de, debit]
  have dh : DW.v V ⟨k26, kn.2, zero, zero⟩ = recordHead (number mem) := by
    simp only [DW.v, e26, en, ez, recordHead]
  have e0 : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := zv
  rw [dm, e0] at emine
  rw [dh, e0] at ehead
  obtain ⟨_, sv, sq, mineAt⟩ := esalt rfl
  rw [eo, ehead.1] at sv sq
  have saltEq : salt.v V = chain H (record mem) := sv
  have my := mineAt (ownerIdx mem).toNat (List.mem_range.mpr (Nat.lt_of_lt_of_le lt le))
    (by simpa using on) (by simp [ei])
  rw [ea, emine.1] at my
  rw [saltEq, e0] at edue
  simp only [e0, List.map_cons, List.map_nil, edue.1] at estart
  refine ⟨le, lt, by simpa [ec, emaxN, maxRightsNames] using names on, my, emine.2,
    ⟨ehead.2, sq⟩, edue.2, estart.2.1, ?_⟩
  have c := calls _ (call on) rfl (by dsimp only; rw [erid]; rfl)
  change TxChainPost H Q mem (V base.id) (V nr.1.id) (start.v V) (rh.v V) (tx.v V) at c
  rw [ebase, ec, estart.1, (erh rfl).1, et] at c
  exact c

end Calls


section Entry

open Pool5Leg (hash32FramedSpec rawSpec absorbSpec chunksSpec frontierSpec viewSpec frontierPushSpec
  frontierRootSpec keySpec outputs EmptyTableValid PathCallsChecked readD50 gapLeaf expectedTxSpec scopeSpec bindingSpec
  readNode_bwp neZeroD_bwp frontierM_bwp viewM_bwp hash32FramedM_bwp eqDM'_bwp
  frontierPushM_bwp sameGridM_bwp frontierRootM_bwp insertM_bwp ShownAt shownEdit d50Val publish_bwp accepted_region emptyTable_valid)


attribute [local irreducible] hash32FramedSpec rawSpec absorbSpec chunksSpec frontierSpec viewSpec frontierPushSpec
  frontierRootSpec keySpec

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Native movement is published only by Exit and SolPay. The RightPay
debit is carried in the rights book, with zero in both public ports. -/
def amount (mem : Heap) : Word :=
  if (mem 7#64).1 = 0#64 then 0#64 else if (mem 7#64).1 = 1#64 then (mem 8#64).1 + (mem 8#64).2 else (mem 8#64).1

def nativeDelta (mem : Heap) : Word :=
  if (mem 7#64).1 = 1#64 ∨ (mem 7#64).1 = 2#64 then 0#64 - amount mem else 0#64

def expected (mem : Heap) : List Word :=
  [(mem 7#64).1, nativeDelta mem, 0#64] ++
    (recAt mem 0#64).words ++ [(mem 6#64).1, (mem 6#64).2] ++ (recAt mem 2#64).words ++ (recAt mem 4#64).words

theorem expected_length (mem : Heap) : (expected mem).length = 17 := rfl

def Published : RegionContract := fun mem _ _ _ ret =>
  recAt mem (mem ret).1 = recAt mem 32#64 ∧ outputs mem (mem ret).2 17 = expected mem

structure Authenticated (P : Permutation) (C : SRec → Prop) (mem : Heap) : Prop where
  childPos : 0 < (mem 9#64).1.toNat
  childEven : (mem 9#64).1.getLsbD 0 = false
  childLow : (mem 9#64).1.toNat < 2 ^ 32
  childCall : ∃ f f', C ⟨0#64, 0#64, (mem 9#64).1, f, (mem ((mem 9#64).1 + 4#64)).2, f', 0#64, []⟩
  childDescOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let d := dgS (heapStream mem out) 0
    d = recAt mem 14#64 ∨ (d = recAt mem 30#64 ∧ 4 ^ initialDepth ≤ (mem 16#64).1.toNat)
  childWordsOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let op := (mem 7#64).1
    let pubOut := if op = 0#64 then 0#64 else if op = 1#64 then (mem 8#64).1 + (mem 8#64).2 else (mem 8#64).1
    let pubAsset : Dg := ⟨asset P mem, 0#64, 0#64, 0#64⟩
    let bnd := bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64) (recAt mem 0#64) op (mem 8#64).1 (mem 8#64).2
    dgS S (nameWords + 0) = recAt mem (BitVec.ofNat 64 anchorsAt + ((mem 18#64).1 <<< (1 : UInt8).toNat)) ∧
    dgS S (nameWords + 4) = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) ∧
    dgS S (nameWords + 8) ≠ Dg.zero ∧
    dgS S (nameWords + 12) ≠ Dg.zero ∧
    dgS S (nameWords + 8) ≠ dgS S (nameWords + 12) ∧
    dgS S (nameWords + 28) = pubAsset ∧
    S (nameWords + 32) = pubOut ∧
    dgS S (nameWords + 33) = bnd ∧
    dgS S (nameWords + 37) = bnd

structure StateUpdate (P : Permutation) (mem : Heap) : Prop where
  newNotes :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    dgS S (nameWords + 16) ≠ Dg.zero ∧
    dgS S (nameWords + 20) ≠ Dg.zero ∧
    dgS S (nameWords + 24) ≠ Dg.zero
  frontierUpdated :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let (left0, _) := frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1
    let (n1, left1) := frontierPushSpec P (mem 16#64).1 left0 (dgS S (nameWords + 16))
    let (n2, left2) := frontierPushSpec P n1 left1 (dgS S (nameWords + 20))
    let (n3, left3) := frontierPushSpec P n2 left2 (dgS S (nameWords + 24))
    let (claimed, _) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
    (∀ p ∈ left3.toList.zip claimed.toList, ∀ q ∈ p.1.toList.zip p.2.toList, q.1 = q.2) ∧
    frontierRootSpec P n3 left3 = recAt mem (BitVec.ofNat 64 anchorsAt + ((mem 16#64).2 <<< (1 : UInt8).toNat))
  nullifiersAndPostOk :
    let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
    let S := heapStream mem out
    let n3 := (mem 16#64).1 + 1#64 + 1#64 + 1#64
    let (_, postTree) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
    let full := decide ((mem 16#64).2 = BitVec.ofNat 64 256)
    let newBase := if full then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt
    let count := if full then (mem 16#64).2 else (mem 16#64).2 + 1#64
    let t0 : VState D50 := ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩
    ∃ (mid last : VState D50),
      ShownAt P mem proofAt t0 (d50Val (keySpec P (dgS S (nameWords + 8)))) mid ∧
      ShownAt P mem (proofAt + runCells) mid (d50Val (keySpec P (dgS S (nameWords + 12)))) last ∧
      viewSpec P mem postTree (BitVec.ofNat 64 last.depth) last.root (BitVec.ofNat 64 last.next)
        newBase count (mem 19#64).1 (mem 19#64).2 (mem 18#64).2 (readD50 mem 24#64) = recAt mem 32#64

/-- Complete semantic postcondition discharged by `transitionM` on arena `mem`
for public arguments `args` and pre-state root `pre`. -/
structure EntryValid (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop)
    (mem : Heap) (args pre : Dg) : Prop extends Authenticated P C mem, StateUpdate P mem where
  sentinel : (mem 9#64).2 = 0#64
  smallNeZero : recAt mem 14#64 ≠ Dg.zero
  wideNeZero : recAt mem 30#64 ≠ Dg.zero
  narrowRoom : recAt mem 30#64 = d12Only → (mem 16#64).1.toNat ≤ 4 ^ initialDepth - 4
  termsCommit : MaspTerms.commit H ⟨recAt mem 28#64, recAt mem 14#64, recAt mem 30#64⟩ = args
  termsChain : ChainIn H Q Dg.zero [⟨tagMaspLeg, 0#64, 16, 40⟩, recAt mem 28#64, recAt mem 14#64, recAt mem 30#64]
  presentBound : (mem 18#64).2.toNat ≤ 1
  anchorsBound : (mem 16#64).2.toNat ≤ 256
  anchorIdxLt : (mem 18#64).1.toNat < (mem 16#64).2.toNat
  notesRoom : (mem 16#64).1.toNat ≤ pool5Cap - 3
  preRootCanon : Canonical (readD50 mem 20#64)
  prePendingCanon : Canonical (readD50 mem 24#64)
  preViewOk :
    let (_, preTree) := frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1
    viewSpec P mem preTree (mem 17#64).1 (readD50 mem 20#64) (mem 17#64).2
      (BitVec.ofNat 64 anchorsAt) (mem 16#64).2 (mem 19#64).1 (mem 19#64).2
      (mem 18#64).2 (readD50 mem 24#64) = pre
  opKindLt : (mem 7#64).1.toNat < 4
  rights : (mem 7#64).1 = 3#64 → RightPayment H Q mem
  exitGuards : (mem 7#64).1 = 1#64 →
    (mem 8#64).1.toNat < amountLimit ∧ (mem 8#64).2.toNat < amountLimit ∧
    0 < ((mem 8#64).1 + (mem 8#64).2).toNat ∧ ((mem 8#64).1 + (mem 8#64).2).toNat < amountLimit
  payGuards : (mem 7#64).1 = 2#64 ∨ (mem 7#64).1 = 3#64 →
    0 < (mem 8#64).1.toNat ∧ (mem 8#64).1.toNat < amountLimit ∧ (mem 8#64).2 = 0#64
  renewGuards : (mem 7#64).1 = 0#64 → (mem 8#64).1 = 0#64 ∧ (mem 8#64).2 = 0#64
  txBinding : ((mem 7#64).1 = 0#64 ∨ (mem 7#64).1 = 1#64) →
    expectedTxSpec H (recAt mem 12#64) (recAt mem 10#64) (mem 8#64).1 (mem 7#64).1 (recAt mem 2#64) = recAt mem 0#64

/- As in GeneralVenueSound's venue_lt, follow the emitted wire counts
backwards. A fragment can leave the count unchanged, a primitive increases
it strictly. Re-solving all inequalities of a long entry at every bind
makes elaboration quadratic even for wires read immediately afterwards. -/
open Lean Meta Elab Tactic in
elab "masp_wire" : tactic => withMainContext do
  let goal ← getMainGoal
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let strict := t.isAppOf ``LT.lt
  unless strict || t.isAppOf ``LE.le do failure
  let x := t.appFn!.appArg!
  let end_ := t.appArg!
  let mut stop := end_
  let mut path := mkApp (mkConst ``Nat.le_refl) end_
  for id in (← getLCtx).getFVarIds.reverse do
    let d ← id.getDecl
    let tp := d.type.consumeMData
    let lt := tp.isAppOf ``LT.lt
    unless (lt || tp.isAppOf ``LE.le) && tp.appArg! == stop do continue
    let left := tp.appFn!.appArg!
    if lt && strict && (← isDefEq left x) then
      goal.assign (mkApp5 (mkConst ``Nat.lt_of_lt_of_le) left stop end_ d.toExpr path)
      replaceMainGoal []
      return
    unless left.isFVar do continue
    let step := if lt then mkApp3 (mkConst ``Nat.le_of_lt) left stop d.toExpr else d.toExpr
    path := mkApp5 (mkConst ``Nat.le_trans) left stop end_ step path
    stop := left
    if !strict && stop == x then
      goal.assign path
      replaceMainGoal []
      return
  failure

local macro_rules
  | `(tactic| wlt) => `(tactic| first
      | masp_wire
      | omega
      | (dsimp only [cw, dwAt, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]; omega))

local macro_rules
  | `(tactic| dlt) => `(tactic| first
      | exact DW.Lt.mono (by assumption) (by wlt)
      | exact ⟨by wlt, by wlt, by wlt, by wlt⟩)

structure Spent.Bound (x : Spent) (m : Nat) : Prop where
  n0 : x.nf0.Lt m
  n1 : x.nf1.Lt m
  c0 : x.cm0.Lt m
  c1 : x.cm1.Lt m
  c2 : x.cm2.Lt m

def Spent.From (x : Spent) (V : Nat → Word) (mem : Heap) : Prop :=
  let out := (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2
  let S := heapStream mem out
  x.nf0.v V = dgS S (nameWords + 8) ∧ x.nf1.v V = dgS S (nameWords + 12) ∧
  x.cm0.v V = dgS S (nameWords + 16) ∧ x.cm1.v V = dgS S (nameWords + 20) ∧
  x.cm2.v V = dgS S (nameWords + 24)

/-- The child pointer returned by region 0 and the five four-word loads
select the exact commitments and nullifiers that settlement will use. -/
theorem Spent.of_reads {out base : Wire} {nf0 nf1 cm0 cm1 cm2 : DW}
    (child : V base.id = (mem 9#64).1)
    (ptr : V out.id = V base.id + (mem (V base.id + 4#64)).2)
    (hn0 : nf0.v V = dgS (heapStream mem (V out.id)) (nameWords + 8))
    (hn1 : nf1.v V = dgS (heapStream mem (V out.id)) (nameWords + 12))
    (hc0 : cm0.v V = dgS (heapStream mem (V out.id)) (nameWords + 16))
    (hc1 : cm1.v V = dgS (heapStream mem (V out.id)) (nameWords + 20))
    (hc2 : cm2.v V = dgS (heapStream mem (V out.id)) (nameWords + 24)) :
    Spent.From ⟨nf0, nf1, cm0, cm1, cm2⟩ V mem := by
  rw [child] at ptr
  simp only [Spent.From, hn0, hn1, hc0, hc1, hc2, ptr, and_self]

set_option maxHeartbeats 6000000 in
theorem authenticateM_bwp (hp : IsPerm P sponge)
    {tx account inst recipient smallDesc wideDesc pubAsset z : DW}
    {zero amt0 fee pubOut childBase next base anchorIdx : Wire} {isRenew isExit : W .mask}
    (htx : tx.Lt n) (hacc : account.Lt n) (hinst : inst.Lt n) (hrecLt : recipient.Lt n)
    (hsm : smallDesc.Lt n) (hwd : wideDesc.Lt n) (hpa : pubAsset.Lt n) (hzlt : z.Lt n)
    (hz : zero.id < n) (ha : amt0.id < n) (hf : fee.id < n) (hpout : pubOut.id < n)
    (hc : childBase.id < n) (hne : next.id < n) (hb : base.id < n) (hi : anchorIdx.id < n)
    (hr : isRenew.id < n) (he : isExit.id < n)
    (etx : tx.v V = recAt mem 0#64) (eacc : account.v V = recAt mem 2#64)
    (einst : inst.v V = recAt mem 4#64) (hr10 : recipient.v V = recAt mem 10#64)
    (hsd14 : smallDesc.v V = recAt mem 14#64) (hwd30 : wideDesc.v V = recAt mem 30#64)
    (hpa_eq : pubAsset.v V = ⟨asset P mem, 0#64, 0#64, 0#64⟩) (hzz : z.v V = Dg.zero)
    (hzero : V zero.id = 0#64) (eamt : V amt0.id = (mem 8#64).1) (efee : V fee.id = (mem 8#64).2)
    (epout : V pubOut.id = amount mem) (hc9_1 : V childBase.id = (mem 9#64).1)
    (hn16_1 : V next.id = (mem 16#64).1) (hkanc : V base.id = BitVec.ofNat 64 anchorsAt)
    (ha18_1 : V anchorIdx.id = (mem 18#64).1)
    (eren : (V isRenew.id).getLsbD 0 = decide ((mem 7#64).1 = 0#64))
    (eext : (V isExit.id).getLsbD 0 = decide ((mem 7#64).1 = 1#64)) :
    SemBWP mem sponge C V g true n es
      (authenticateM tx account inst recipient smallDesc wideDesc pubAsset z
        zero amt0 fee pubOut childBase next base anchorIdx isRenew isExit)
      (fun x m _ => n ≤ m ∧ x.Bound m ∧ x.From V mem ∧ Authenticated P C mem) := by
  unfold authenticateM k
  -- Scope & binding
  refine (hash32FramedM_bwp hp "solana-squared.shielded-scope/v1" (parts := [(32, inst.wires), (32, account.wires)])
    (fun p hp' x hx => by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hinst
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> wlt
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> wlt)).step ?_
  intro sc _ _ _ ⟨_, hsc, hvsc⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-renew/v1" (parts := [(32, sc.wires)])
    (fun p hp' x hx => by
      have ⟨hs1, hs2, hs3, hs4⟩ := hsc
      simp at hp'; subst hp'
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> wlt)).step ?_
  intro bRenew _ _ _ ⟨_, hbRenew, hvbRenew⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-exit/v1"
    (parts := [(32, sc.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]) ?_).step ?_
  · have ⟨hs1, hs2, hs3, hs4⟩ := hsc
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hrecLt
    intro p hp' x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> wlt
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> wlt
    · simp at hx; subst hx; omega
    · simp at hx; subst hx; omega
  intro bExit _ _ _ ⟨_, hbExit, hvbExit⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-pay/v1"
    (parts := [(32, sc.wires), (32, tx.wires), (8, [amt0])]) ?_).step ?_
  · have ⟨hs1, hs2, hs3, hs4⟩ := hsc
    obtain ⟨ht1, ht2, ht3, ht4⟩ := htx
    intro p hp' x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> wlt
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> wlt
    · simp at hx; subst hx; omega
  intro bPay _ _ _ ⟨_, hbPay, hvbPay⟩
  bfrag muxD_bwp (by wlt) (hbExit.mono (by wlt)) hbPay with bEP hbEP
  bfrag muxD_bwp (by wlt) (hbRenew.mono (by wlt)) (by dlt) with bnd hbnd
  -- Invoke TransparentMachine region 0 on childBase
  bstep uChild hchildPos
  refine (childM_bwp (by wlt)).step ?_
  intro out _ _ _ ⟨_, houtId, hchEven, hchLow, hchCall, houtVal⟩
  bfrag fourM_bwp (by wlt) 0 0 with p5Desc hp5Desc
  bfrag eqDM'_bwp (by dlt) (by dlt) with wide hwide
  bfrag eqDM'_bwp (by dlt) (by dlt) with isSm hisSm
  bstep descOk hdescOk
  bstep uDesc hdescReq
  bstep kinit4 hkinit4
  refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hwideGe⟩
  -- Bind all 37 public words + 4 context words
  bfrag fourM_bwp (by wlt) nameWords 0 with anchor hanchor
  bfrag fourM_bwp (by wlt) nameWords 4 with scOut hscOut
  refine (sameD_bwp (hsc.mono (by wlt)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hscSame⟩
  bfrag fourM_bwp (by wlt) nameWords 8 with nf0 hnf0
  bfrag fourM_bwp (by wlt) nameWords 12 with nf1 hnf1
  bfrag fourM_bwp (by wlt) nameWords 16 with cm0 hcm0
  bfrag fourM_bwp (by wlt) nameWords 20 with cm1 hcm1
  bfrag fourM_bwp (by wlt) nameWords 24 with cm2 hcm2
  bfrag fourM_bwp (by wlt) nameWords 28 with paOut hpaOut
  refine (sameD_bwp (hpa.mono (by wlt)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpaSame⟩
  bfrag wordM_bwp (by wlt) (nameWords + 32) with poOut hpoOut
  bstep uPo hpoSame
  bfrag fourM_bwp (by wlt) nameWords 33 with b33 hb33
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb33Same⟩
  bfrag fourM_bwp (by wlt) nameWords 37 with b37 hb37
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb37Same⟩
  -- Nullifiers distinct and nonzero, anchor in window
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf0Nz⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf1Nz⟩
  bfrag eqDM'_bwp (by dlt) (by dlt) with nfEq hnfEq
  bstep nfNe hnfNe
  bstep uNfDist hnfDist
  bstep shIdx hshIdx
  bstep ancPtr hancPtr
  bfrag readD_bwp (by wlt) with ancCell hancCell
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hancSame⟩
  refine .pure fun _ _ _ => ?_
  have wm : ∀ x : DW, x.wires.map (fun w => V w.id) = (x.v V).words := fun _ => rfl
  refine ⟨by wlt, ?_, ?_, ?_⟩
  · exact ⟨by dlt, by dlt, by dlt, by dlt, by dlt⟩
  · exact Spent.of_reads (out := out) (base := childBase) hc9_1 houtVal hnf0 hnf1 hcm0 hcm1 hcm2
  refine {
    childPos := by simpa [hzero, hc9_1] using hchildPos
    childEven := by simpa [hc9_1] using hchEven
    childLow := by simpa [hc9_1] using hchLow
    childCall := by simpa [hc9_1] using hchCall
    childDescOk := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hok : (V wide.id).getLsbD 0 = true ∨ (V isSm.id).getLsbD 0 = true := by
        rw [hdescOk, BitVec.getLsbD_or, Bool.or_eq_true] at hdescReq; exact hdescReq
      rcases hok with hw | hs'
      · have hweq : dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = recAt mem 30#64 := by
          rw [hwide, maskOf_getLsbD_zero] at hw
          have := (of_decide_eq_true hw).symm
          simpa [hwd30, hp5Desc, hout'] using this
        have hge : 4 ^ initialDepth ≤ (mem 16#64).1.toNat := by
          have := hwideGe (by simp [hw])
          have hk_nat : (BitVec.ofNat 64 (4 ^ initialDepth)).toNat = 4 ^ initialDepth := by unfold initialDepth; decide
          simpa [hkinit4, hk_nat, hn16_1] using this
        exact Or.inr ⟨hweq, hge⟩
      · rw [hisSm, maskOf_getLsbD_zero] at hs'
        have := (of_decide_eq_true hs').symm
        exact Or.inl (by simpa [hsd14, hp5Desc, hout'] using this)
    childWordsOk := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have hsc_eq : sc.v V = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) := by
        simp only [List.map_cons, List.map_nil, wm, einst, eacc] at hvsc
        exact hvsc
      have hbnd_eq : bnd.v V = bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64) (recAt mem 0#64)
          (mem 7#64).1 (mem 8#64).1 (mem 8#64).2 := by
        have hbr : bRenew.v V = hash32FramedSpec P "solana-squared.shielded-renew/v1" [(32, (sc.v V).words)] := by
          simp only [List.map_cons, List.map_nil, wm] at hvbRenew
          exact hvbRenew
        have hbe : bExit.v V = hash32FramedSpec P "solana-squared.shielded-exit/v1"
            [(32, (sc.v V).words), (32, (recAt mem 10#64).words), (8, [(mem 8#64).1]), (8, [(mem 8#64).2])] := by
          simp only [List.map_cons, List.map_nil, wm, hr10, eamt, efee] at hvbExit
          exact hvbExit
        have hbp : bPay.v V = hash32FramedSpec P "solana-squared.shielded-pay/v1"
            [(32, (sc.v V).words), (32, (recAt mem 0#64).words), (8, [(mem 8#64).1])] := by
          simp only [List.map_cons, List.map_nil, wm, etx, eamt] at hvbPay
          exact hvbPay
        simp only [bindingSpec, hbnd, hbEP, eren, eext, hbr, hbe, hbp, hsc_eq, decide_eq_true_eq]
      have hne_nf : nf0.v V ≠ nf1.v V := by
        rw [hnfNe, hnfEq, maskOf_not_eq, maskOf_getLsbD_zero] at hnfDist
        simpa using hnfDist
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := (hancSame rfl).symm.trans hanchor
        simpa [hancCell, hancPtr, hshIdx, hkanc, ha18_1, hout'] using h.symm
      · have h := (hscSame rfl).symm.trans hsc_eq
        simpa [hscOut, hout'] using h
      · simpa [hnf0, hout'] using hnf0Nz
      · simpa [hnf1, hout'] using hnf1Nz
      · simpa [hnf0, hnf1, hout'] using hne_nf
      · have h := (hpaSame rfl).symm.trans hpa_eq
        simpa [hpaOut, hout'] using h
      · have h := hpoSame.symm.trans epout
        simpa [hpoOut, hout', amount] using h
      · have h := (hb33Same rfl).symm.trans hbnd_eq
        simpa [hb33, hout'] using h
      · have h := (hb37Same rfl).symm.trans hbnd_eq
        simpa [hb37, hout'] using h
  }

set_option maxHeartbeats 6000000 in
theorem settleM_bwp (hp : IsPerm P sponge) (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C)
    {next base count depth serial reserve0 reserve1 present : Wire} {left0 : Array (Array DW)}
    {z post : DW} {root pending preTree : Node} {x : Spent}
    (hn : next.id < n) (hleft0 : Pool5Leg.Grid.Lt left0 n) (hzlt : z.Lt n) (hb : base.id < n) (hc : count.id < n)
    (hd : depth.id < n) (hroot : root.Lt n) (hs : serial.id < n)
    (hr0 : reserve0.id < n) (hr1 : reserve1.id < n) (ha : present.id < n)
    (hpend : pending.Lt n) (hpost : post.Lt n) (hx : x.Bound n)
    (hn16_1 : V next.id = (mem 16#64).1) (hkanc : V base.id = BitVec.ofNat 64 anchorsAt)
    (hn16_2 : V count.id = (mem 16#64).2)
    (hd17_1 : V depth.id = (mem 17#64).1) (hrt20 : root.val V = readD50 mem 20#64)
    (hd17_2 : V serial.id = (mem 17#64).2)
    (hr19_1 : V reserve0.id = (mem 19#64).1) (hr19_2 : V reserve1.id = (mem 19#64).2)
    (ha18_2 : V present.id = (mem 18#64).2) (hpd24 : pending.val V = readD50 mem 24#64)
    (epost : post.v V = recAt mem 32#64) (hzz : z.v V = Dg.zero) (fromChild : x.From V mem)
    (e0 : frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1 = (Pool5Leg.Grid.val V left0, preTree.val V)) :
    SemBWP mem sponge C V g true n es
      (settleM next left0 z base count ⟨depth, root, serial⟩ reserve0 reserve1 present pending post x)
      (fun _ m _ => n ≤ m ∧ StateUpdate P mem) := by
  unfold settleM k
  obtain ⟨hnf0, hnf1, hcm0, hcm1, hcm2⟩ := fromChild
  obtain ⟨hl0, hl1', hl2', hl3', hl4'⟩ := hx
  -- Dynamic-depth frontier push x3 + post frontier + newRoot
  refine (frontierPushM_bwp hp (by wlt) (hleft0.mono (by wlt)) (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro fp1 _ _ _ ⟨_, hn1, hl1, hcm0Nz, hfp1v⟩
  rcases fp1 with ⟨n1W_, left1⟩
  dsimp only at hn1 hl1 hfp1v ⊢
  refine (frontierPushM_bwp hp hn1 hl1 (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro fp2 _ _ _ ⟨_, hn2, hl2, hcm1Nz, hfp2v⟩
  rcases fp2 with ⟨n2W_, left2⟩
  dsimp only at hn2 hl2 hfp2v ⊢
  refine (frontierPushM_bwp hp hn2 hl2 (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro fp3 _ _ _ ⟨_, hn3, hl3, hcm2Nz, hfp3v⟩
  rcases fp3 with ⟨n3W_, left3⟩
  dsimp only at hn3 hl3 hfp3v ⊢
  bstep kpost hkpost
  refine (frontierM_bwp hp (by wlt) (by wlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro frPost _ _ _ ⟨_, hclaimed, hpostTree, hfrPostv⟩
  rcases frPost with ⟨claimed, postTree⟩
  dsimp only at hclaimed hpostTree hfrPostv ⊢
  refine (sameGridM_bwp (left3.toList.zip claimed.toList) ?_).step ?_
  · rintro ⟨ra, rb⟩ hp'
    have ⟨h1, h2⟩ := List.of_mem_zip hp'
    obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
    obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
    subst e1 e2
    exact ⟨fun k hk => DW.Lt.mono (hl3 i hi k hk) (by wlt), fun k hk => DW.Lt.mono (hclaimed j hj k hk) (by wlt)⟩
  intro _ _ _ _ ⟨_, hgridEq⟩
  refine (frontierRootM_bwp hp (by wlt) (hl3.mono (by wlt)) (hzlt.mono (by wlt)) hzz).step ?_
  intro newRoot _ _ _ ⟨_, hnewRoot, hnewRootv⟩
  bstep shN hshN
  bstep newAncPtr hnewAncPtr
  bfrag readD_bwp (by wlt) with newAncCell hnewAncCell
  refine (sameD_bwp (hnewRoot.mono (by wlt)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnewAncSame⟩
  -- Anchor window FIFO shift
  bstep k256b hk256b
  bstep fullW hfullW
  bstep base2 hbase2
  bstep newBase hnewBase
  bstep n1W hn1W
  bstep countW hcountW
  -- Two sequential GlobalNullifiers insertions
  refine (insertM_bwp hp htbl hpath proofAt ⟨by wlt, hroot.mono (by wlt), by wlt⟩ (by dlt)).step ?_
  intro first _ _ _ ⟨_, hfirst, hins1⟩
  refine (insertM_bwp hp htbl hpath (proofAt + runCells) hfirst (by dlt)).step ?_
  intro last _ _ _ ⟨_, hlast, hins2⟩
  -- Post View commitment
  refine (viewM_bwp hp (hpostTree.mono (by wlt)) hlast (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (hpend.mono (by wlt))).step ?_
  intro postState _ _ _ ⟨_, hpostState, hpostStatev⟩
  refine (sameD_bwp hpostState (hpost.mono (by wlt))).weaken ?_
  intro _ m _ _ ⟨_, hpostEq⟩
  refine ⟨by wlt, ?_⟩
  refine {
    newNotes := by
      dsimp only
      rw [← hcm0, ← hcm1, ← hcm2]
      exact ⟨hcm0Nz, hcm1Nz, hcm2Nz⟩
    frontierUpdated := by
      have e1 := hfp1v.symm
      rw [hcm0, hn16_1] at e1
      have e2 := hfp2v.symm
      rw [hcm1] at e2
      have e3 := hfp3v.symm
      rw [hcm2] at e3
      have e4 : frontierSpec P mem (BitVec.ofNat 64 postAt) (V n3W_.id) = (Pool5Leg.Grid.val V claimed, postTree.val V) := by
        rw [← hkpost]; exact hfrPostv.symm
      simp only [e0, e1, e2, e3, e4]
      refine ⟨?_, ?_⟩
      · intro p hp' q hq'
        have hzip : (Pool5Leg.Grid.val V left3).toList.zip (Pool5Leg.Grid.val V claimed).toList =
            (left3.toList.zip claimed.toList).map (fun r => (r.1.map (DW.v V), r.2.map (DW.v V))) := by
          simp only [Pool5Leg.Grid.val, Array.toList_map, List.zip_map]; rfl
        rw [hzip, List.mem_map] at hp'
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp'
        have hqzip : (a.map (DW.v V)).toList.zip (b.map (DW.v V)).toList =
            (a.toList.zip b.toList).map (fun x => (x.1.v V, x.2.v V)) := by
          simp only [Array.toList_map, List.zip_map]; rfl
        rw [hqzip, List.mem_map] at hq'
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hq'
        exact hgridEq (a, b) hab (x, y) hxy
      · have hnr := hnewRootv.symm.trans (hnewAncSame rfl)
        rw [hnewAncCell, hnewAncPtr, hshN, hkanc, hn16_2] at hnr
        exact hnr
    nullifiersAndPostOk := by
      have hn3_eq : V n3W_.id = (mem 16#64).1 + 1#64 + 1#64 + 1#64 := by
        have h1 : V n1W_.id = (mem 16#64).1 + 1#64 := by
          have := congrArg Prod.fst hfp1v; simpa [frontierPushSpec, hn16_1] using this
        have h2 : V n2W_.id = V n1W_.id + 1#64 := by
          have := congrArg Prod.fst hfp2v; simpa [frontierPushSpec] using this
        have h3 : V n3W_.id = V n2W_.id + 1#64 := by
          have := congrArg Prod.fst hfp3v; simpa [frontierPushSpec] using this
        rw [h3, h2, h1]
      have hpostTree_eq : postTree.val V = (frontierSpec P mem (BitVec.ofNat 64 postAt) ((mem 16#64).1 + 1#64 + 1#64 + 1#64)).2 := by
        have := congrArg Prod.snd hfrPostv; simpa [hkpost, hn3_eq] using this
      have hfull_eq : (V fullW.id).getLsbD 0 = decide ((mem 16#64).2 = BitVec.ofNat 64 256) := by
        rw [hfullW, maskOf_getLsbD_zero, hn16_2, hk256b]
      have hnb_eq : V newBase.id = if decide ((mem 16#64).2 = BitVec.ofNat 64 256) then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt := by
        rw [hnewBase, hfull_eq, hbase2, hkanc]
      have hcnt_eq : V countW.id = if decide ((mem 16#64).2 = BitVec.ofNat 64 256) then (mem 16#64).2 else (mem 16#64).2 + 1#64 := by
        rw [hcountW, hfull_eq, hn1W, hn16_2]
      refine ⟨first.toV V, last.toV V, ?_, ?_, ?_⟩
      · simpa [Pool5Leg.Tree.toV, hd17_1, hrt20, hd17_2, hnf0] using hins1
      · simpa [Pool5Leg.Tree.toV, hnf1] using hins2
      · have hpv := hpostStatev.symm.trans ((hpostEq rfl).trans epost)
        have hd_bv : BitVec.ofNat 64 (last.toV V).depth = V last.depth.id := by
          simp [Pool5Leg.Tree.toV]
        have hn_bv : BitVec.ofNat 64 (last.toV V).next = V last.next.id := by
          simp [Pool5Leg.Tree.toV]
        simpa [hd_bv, hn_bv, Pool5Leg.Tree.toV, hpostTree_eq, hnb_eq, hcnt_eq, hr19_1, hr19_2, ha18_2, hpd24] using hpv
  }

set_option maxHeartbeats 6000000 in
theorem transitionM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (calls : TxCalls H Q mem C) (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C)
    {tx account inst post : DW} {opKind amt0 fee outExit pubOut : Wire}
    {isRenew isExit isSolPay isRightPay : W .mask}
    (htx : tx.Lt n) (hacc : account.Lt n) (hinst : inst.Lt n) (hpost : post.Lt n)
    (hop : opKind.id < n) (hamt : amt0.id < n) (hfee : fee.id < n)
    (hoex : outExit.id < n) (hpout : pubOut.id < n)
    (hren : isRenew.id < n) (hext : isExit.id < n) (hsol : isSolPay.id < n) (hrp : isRightPay.id < n)
    (etx : tx.v V = recAt mem 0#64) (eacc : account.v V = recAt mem 2#64)
    (einst : inst.v V = recAt mem 4#64) (epost : post.v V = recAt mem 32#64)
    (eop : V opKind.id = (mem 7#64).1)
    (eamt : V amt0.id = (mem 8#64).1) (efee : V fee.id = (mem 8#64).2)
    (eoex : V outExit.id = V amt0.id + V fee.id)
    (epout : V pubOut.id = if V opKind.id = 0#64 then 0#64 else if V opKind.id = 1#64 then V amt0.id + V fee.id else V amt0.id)
    (eren : (V isRenew.id).getLsbD 0 = decide (V opKind.id = 0#64))
    (eext : (V isExit.id).getLsbD 0 = decide (V opKind.id = 1#64))
    (esol : (V isSolPay.id).getLsbD 0 = decide (V opKind.id = 2#64))
    (erp : (V isRightPay.id).getLsbD 0 = decide (V opKind.id = 3#64)) :
    SemBWP mem sponge C V g true n es
      (transitionM tx account inst post opKind amt0 fee outExit pubOut isRenew isExit isSolPay isRightPay)
      (fun _ m _ => n ≤ m ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold transitionM k
  bstep zero hzero
  bstep one hone
  let z : DW := ⟨zero, zero, zero, zero⟩
  have hzz : z.v V = Dg.zero := by simp [z, DW.v, hzero, Dg.zero]
  have hzlt : z.Lt _ := ⟨by wlt, by wlt, by wlt, by wlt⟩
  bstep k9 hk9; bstep ca hca
  bstep k10 hk10; refine (readD_bwp (by wlt)).step ?_
  intro recipient _ _ _ ⟨_, hrecLt, hrecip⟩
  replace hrecip := hrecip rfl
  bstep k12 hk12; bfrag readD_bwp (by wlt) with salt hsalt
  bstep k14 hk14; bfrag readD_bwp (by wlt) with smallDesc hsmallDesc
  bstep k30 hk30; bfrag readD_bwp (by wlt) with wideDesc hwideDesc
  bstep k16 hk16; bstep nn hnn
  bstep k17 hk17; bstep dn hdn
  bstep k18 hk18; bstep ap hap
  bstep k19 hk19; bstep res hres
  bstep k20 hk20
  refine (readNode_bwp (by wlt)).step ?_
  intro root _ _ _ ⟨_, hroot, hrootCan, hrootVal⟩
  bstep k24 hk24
  refine (readNode_bwp (by wlt)).step ?_
  intro pending _ _ _ ⟨_, hpend, hpendCan, hpendVal⟩
  bstep k28 hk28; bfrag readD_bwp (by wlt) with vk hvk
  bstep uAsset hassetPos
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro _ _ _ _ ⟨_, hsmallNz⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro _ _ _ _ ⟨_, hwideNz⟩
  bstep marker emarker
  bfrag eqDM'_bwp (by dlt) (by dlt) with narrow enarrow
  bstep knarrow eknarrow
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnarrow⟩
  bstep ktag hktag; bstep ksd hksd; bstep kmd hkmd
  bfrag chainM_bwp hs _ (hzlt.mono (by wlt)) (by dall) with terms hterms
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsEq⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpresBd⟩
  bstep k256 hk256
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hnBd⟩
  bstep uIdx hidxLt
  bstep kcap3 hkcap3
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hnextBd⟩
  bstep kfront hkfront
  refine (frontierM_bwp hp (by wlt) (by wlt) (hzlt.mono (by wlt)) hzz).step ?_
  intro fr0 _ _ _ ⟨_, hleft0, hpreTree, hfr0v⟩
  rcases fr0 with ⟨left0, preTree⟩
  dsimp only at hleft0 hpreTree hfr0v ⊢
  bstep kanc hkanc
  refine (viewM_bwp hp (hpreTree.mono (by wlt)) (t := ⟨dn.1, root, dn.2⟩)
    (base := kanc) (nW := nn.2) (reserve0 := res.1) (reserve1 := res.2) (present := ap.2)
    ⟨by dsimp; wlt, hroot.mono (by wlt), by dsimp; wlt⟩
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (hpend.mono (by wlt))).step ?_
  intro preV _ _ _ ⟨_, hpreV, hpreVv⟩
  refine (sameD_bwp hpreV (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  -- Operation guards
  bstep k3 hk3
  bstep uOp hopLt
  bstep klim hklim
  refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hren1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hren2⟩
  refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hex1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hex2⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hex3⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hex4⟩
  bstep isPay hisPay
  refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpay1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hpay2⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, hpay3⟩
  -- Transaction digest
  bstep keight hkeight
  bfrag hashD_bwp hs (by dlt) (hzlt.mono (by wlt)) with hd1 hhd1
  bfrag hashD_bwp hs (hzlt.mono (by wlt)) (by dlt) with hd2 hhd2
  bfrag hashD_bwp hs (by dlt) (by dlt) with exitDue hexitDue
  bfrag muxD_bwp (by wlt) (by dlt) (hzlt.mono (by wlt)) with txDue htxDue
  bfrag hashD_bwp hs (by dlt) (by dlt) with hstx hhstx
  bfrag chainM_bwp hs _ (hzlt.mono (by wlt)) (by dall) with expTx hexpTx
  bstep renOrEx hrenOrEx
  refine bwp_whenW_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (htx.mono (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, htxEq⟩
  refine (rightsM_bwp (V := V) (rp := isRightPay) (zero := zero) (amt := amt0) hs hp calls (htx.mono (by wlt)) (hacc.mono (by wlt)) (by wlt)
    (by wlt) (by wlt) etx eacc eamt (by rw [erp, eop]) hzero).step ?_
  intro pubAsset _ _ _ ⟨_, hpa, hpa_eq, hrights⟩
  -- Collect every obligation into EntryValid
  have hc9_1 : V ca.1.id = (mem 9#64).1 := by rw [hca.1]; dsimp only [W.toConsPtr]; rw [hk9]
  have hc9_2 : V ca.2.id = (mem 9#64).2 := by rw [hca.2]; dsimp only [W.toConsPtr]; rw [hk9]
  have hr10 : recipient.v V = recAt mem 10#64 := by rw [hrecip, hk10]
  have hs12 : salt.v V = recAt mem 12#64 := by rw [hsalt, hk12]
  have hsd14 : smallDesc.v V = recAt mem 14#64 := by rw [hsmallDesc, hk14]
  have hwd30 : wideDesc.v V = recAt mem 30#64 := by rw [hwideDesc, hk30]
  have hn16_1 : V nn.1.id = (mem 16#64).1 := by rw [hnn.1]; dsimp only [W.toConsPtr]; rw [hk16]
  have hn16_2 : V nn.2.id = (mem 16#64).2 := by rw [hnn.2]; dsimp only [W.toConsPtr]; rw [hk16]
  have hd17_1 : V dn.1.id = (mem 17#64).1 := by rw [hdn.1]; dsimp only [W.toConsPtr]; rw [hk17]
  have hd17_2 : V dn.2.id = (mem 17#64).2 := by rw [hdn.2]; dsimp only [W.toConsPtr]; rw [hk17]
  have ha18_1 : V ap.1.id = (mem 18#64).1 := by rw [hap.1]; dsimp only [W.toConsPtr]; rw [hk18]
  have ha18_2 : V ap.2.id = (mem 18#64).2 := by rw [hap.2]; dsimp only [W.toConsPtr]; rw [hk18]
  have hr19_1 : V res.1.id = (mem 19#64).1 := by rw [hres.1]; dsimp only [W.toConsPtr]; rw [hk19]
  have hr19_2 : V res.2.id = (mem 19#64).2 := by rw [hres.2]; dsimp only [W.toConsPtr]; rw [hk19]
  have hrt20 : root.val V = readD50 mem 20#64 := by rw [hrootVal, hk20]
  have hpd24 : pending.val V = readD50 mem 24#64 := by rw [hpendVal, hk24]
  have hvk28 : vk.v V = recAt mem 28#64 := by rw [hvk, hk28]
  have hzz' : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := hzz
  have htagv : DW.v V ⟨ktag, zero, ksd, kmd⟩ = ⟨tagMaspLeg, 0#64, 16#64, 40#64⟩ := by
    simp only [DW.v, hktag, hzero, hksd, hkmd]; rfl
  refine (authenticateM_bwp hp (htx.mono (by wlt)) (hacc.mono (by wlt)) (hinst.mono (by wlt))
    (hrecLt.mono (by wlt)) (by dlt) (by dlt) hpa (hzlt.mono (by wlt))
    (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    etx eacc einst hr10 hsd14 hwd30 hpa_eq hzz hzero eamt efee
    (by rw [epout, eop, eamt, efee]; rfl) hc9_1 hn16_1 hkanc ha18_1
    (by rw [eren, eop]) (by rw [eext, eop])).step ?_
  intro spent _ _ _ ⟨_, hb, fromChild, auth⟩
  have e0 : frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1 = (Pool5Leg.Grid.val V left0, preTree.val V) := by
    rw [← hkfront, ← hn16_1]; exact hfr0v.symm
  refine (settleM_bwp hp htbl hpath (preTree := preTree)
    (by wlt) (hleft0.mono (by wlt)) (hzlt.mono (by wlt)) (by wlt) (by wlt)
    (by wlt) (hroot.mono (by wlt)) (by wlt) (by wlt) (by wlt) (by wlt)
    (hpend.mono (by wlt)) (hpost.mono (by wlt)) hb hn16_1 hkanc hn16_2 hd17_1 hrt20 hd17_2
    hr19_1 hr19_2 ha18_2 hpd24 epost hzz fromChild e0).weaken ?_
  intro _ _ _ _ ⟨_, update⟩
  refine ⟨by wlt, ?_⟩
  refine {
    sentinel := by simpa [hzero, hc9_2] using hassetPos
    smallNeZero := by rwa [← hsd14]
    wideNeZero := by rwa [← hwd30]
    narrowRoom := fun disabled => by
      have tag : DW.v V ⟨marker, zero, zero, zero⟩ = d12Only := by
        simp only [DW.v, emarker, hzero, d12Only]
      have on : (V narrow.id).getLsbD 0 = true := by
        rw [enarrow, maskOf_getLsbD_zero]
        exact decide_eq_true (hwd30.trans (disabled.trans tag.symm))
      have lim : (BitVec.ofNat 64 (4 ^ initialDepth - 4)).toNat = 4 ^ initialDepth - 4 := by
        unfold initialDepth; decide
      simpa [eknarrow, hn16_1, lim] using hnarrow (by simp [on])
    termsCommit := by
      have h := hterms.1.symm.trans (htermsEq rfl)
      simp only [List.map_cons, List.map_nil, hzz', htagv, hvk28, hsd14, hwd30] at h
      exact h
    termsChain := by
      have h := hterms.2
      simp only [List.map_cons, List.map_nil, hzz', htagv, hvk28, hsd14, hwd30] at h
      exact h
    presentBound := by simpa [hone, ha18_2] using hpresBd rfl
    anchorsBound := by simpa [hk256, hn16_2] using hnBd rfl
    anchorIdxLt := by simpa [ha18_1, hn16_2] using hidxLt
    notesRoom := by
      have h1 := hnextBd rfl
      have hcap3_nat : (BitVec.ofNat 64 (pool5Cap - 3)).toNat = pool5Cap - 3 := by
        unfold pool5Cap pool5Depth; decide
      simpa [hkcap3, hn16_1, hcap3_nat] using h1
    preRootCanon := hrt20 ▸ hrootCan
    prePendingCanon := hpd24 ▸ hpendCan
    preViewOk := by
      have hpre := hpreVv.symm.trans (hpreEq rfl)
      have hfr2 : preTree.val V = (frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1).2 := by
        have := congrArg Prod.snd hfr0v; simpa [hkfront, hn16_1] using this
      simpa [hfr2, hd17_1, hrt20, hd17_2, hkanc, hn16_2, hr19_1, hr19_2, ha18_2, hpd24] using hpre
    opKindLt := by simpa [hk3, eop] using hopLt
    rights := hrights
    exitGuards := fun hex => by
      have hon : (true && (V isExit.id).getLsbD 0) = true := by rw [eext, eop, hex]; rfl
      have hlim_nat : (BitVec.ofNat 64 amountLimit).toNat = amountLimit := by unfold amountLimit; decide
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [eamt, hklim, hlim_nat] using hex1 hon
      · simpa [efee, hklim, hlim_nat] using hex2 hon
      · simpa [hzero, eoex, eamt, efee] using hex3 hon
      · simpa [eoex, eamt, efee, hklim, hlim_nat] using hex4 hon
    payGuards := fun hpy => by
      have hon : (true && (V isPay.id).getLsbD 0) = true := by
        rw [hisPay, BitVec.getLsbD_or, esol, erp, eop]
        rcases hpy with h|h <;> simp [h]
      have hlim_nat : (BitVec.ofNat 64 amountLimit).toNat = amountLimit := by unfold amountLimit; decide
      exact ⟨by simpa [hzero, eamt] using hpay1 hon, by simpa [eamt, hklim, hlim_nat] using hpay2 hon,
        by simpa [efee, hzero] using hpay3 hon⟩
    renewGuards := fun hrn => by
      have hon : (true && (V isRenew.id).getLsbD 0) = true := by rw [eren, eop, hrn]; rfl
      exact ⟨by simpa [eamt, hzero] using hren1 hon, by simpa [efee, hzero] using hren2 hon⟩
    txBinding := fun hor => by
      have hon : (true && (V renOrEx.id).getLsbD 0) = true := by
        rw [hrenOrEx, BitVec.getLsbD_or, eren, eext, eop]
        rcases hor with h | h <;> simp [h]
      have h := hexpTx.1.symm.trans (htxEq hon)
      have h8 : DW.v V ⟨keight, amt0, zero, zero⟩ = ⟨8#64, (mem 8#64).1, 0#64, 0#64⟩ := by
        simp only [DW.v, hkeight, eamt, hzero]
      simp only [List.map_cons, List.map_nil, hzz', hhstx.1, htxDue, eext, eop, hexitDue.1, hhd2.1, hhd1.1,
        h8, hs12, hr10, eacc, etx, decide_eq_true_eq] at h
      simp only [expectedTxSpec, chain]
      exact h
    toAuthenticated := auth
    toStateUpdate := update
  }

set_option maxHeartbeats 6000000 in

theorem entry_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (htbl : EmptyTableValid P)
    (hpath : PathCallsChecked P mem C) (calls : TxCalls H Q mem C) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ =>
      Published mem 0 0 [] (V r.id) ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold entryProg k
  bstep z hz
  bstep one hone
  bstep txp etxp
  refine (readD_bwp (by omega)).step ?_
  intro tx _ _ _ ⟨_, txlt, etx⟩
  bstep kp ekp
  refine (readD_bwp (by omega)).step ?_
  intro account _ _ _ ⟨_, acclt, ekey⟩
  bstep ip eip
  refine (readD_bwp (by omega)).step ?_
  intro inst _ _ _ ⟨_, instlt, einst⟩
  bstep a6 ha6
  bstep pos hp6
  bstep a7 ha7
  bstep op hop
  bstep a8 ha8
  bstep vals hvals
  bstep sp esp
  refine (readD_bwp (by omega)).step ?_
  intro post _ _ _ ⟨_, postlt, epost⟩
  bstep renew hrenew
  bstep exit hexit
  bstep two htwo
  bstep sol hsol
  bstep three hthree
  bstep rp hrp
  bstep total htotal
  bstep paid hpaid
  bstep pubOut hout
  bstep neg hneg
  bstep moves hmoves
  bstep d0 hd0
  have txe : tx.v V = recAt mem 0#64 := by rw [etx rfl, etxp]
  have ke : account.v V = recAt mem 2#64 := by rw [ekey rfl, ekp]
  have ie : inst.v V = recAt mem 4#64 := by rw [einst rfl, eip]
  have pe : post.v V = recAt mem 32#64 := by rw [epost rfl, esp]
  dsimp only [W.toConsPtr] at hp6 hop hvals
  rw [ha6] at hp6
  rw [ha7] at hop
  rw [ha8] at hvals
  refine (transitionM_bwp hs hp calls htbl hpath
    (txlt.mono (by omega)) (acclt.mono (by omega)) (instlt.mono (by omega)) (postlt.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    txe ke ie pe hop.1 hvals.1 hvals.2 htotal
    (by rw [hout, hpaid, htotal, hrenew, hexit, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hz, hone]; simp)
    (by rw [hrenew, maskOf_getLsbD_zero, hz])
    (by rw [hexit, maskOf_getLsbD_zero, hone])
    (by rw [hsol, maskOf_getLsbD_zero, htwo])
    (by rw [hrp, maskOf_getLsbD_zero, hthree])).step ?_
  intro _ _ _ _ ⟨_, hvalid⟩
  refine (allocD_bwp (postlt.mono (by omega))).step ?_
  intro ptr _ _ _ ⟨_, _, hptr⟩
  refine (publish_bwp _ (by omega) ?_).step ?_
  · obtain ⟨t1, t2, t3, t4⟩ := txlt
    obtain ⟨a1, a2, a3, a4⟩ := acclt
    obtain ⟨i1, i2, i3, i4⟩ := instlt
    intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro tail _ _ _ ⟨_, _, hpub⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨?_, hvalid⟩
  unfold Published
  simp only [W.fromConsPtr, hret, W.fromHashPtr, hptr rfl, epost rfl, esp]
  refine ⟨trivial, hpub.trans ?_⟩
  unfold expected nativeDelta amount
  rw [← txe, ← ke, ← ie]
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd0, hmoves, BitVec.getLsbD_or, Bool.or_eq_true,
    hneg, hout, hpaid, htotal, hsol, htwo, hrenew, hexit, maskOf_getLsbD_zero, decide_eq_true_eq,
    hz, hone, hp6.1, hp6.2, hop.1, hvals.1, hvals.2]
  rfl

/-- An accepted run of the entry, as the run of its program. -/
theorem entry_region {r : SRec} {Post : Word → Prop} (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (h : ∀ (V : Nat → Word) (es : ESt), (∀ i < 8, V (2 + i) = r.carry.getD i 0#64) →
      SemBWP mem sponge (BookSem book mem sponge) V ⟨2 + 8⟩ true (3 + 8) es entryProg (fun o _ _ => Post (V o.id))) :
    Post r.ret :=
  accepted_region (has_of book 12 (by decide) book_ids entryId (SemM.regionC entryId "masp_entry" 1 8 entryProg) rfl) run id ok h

/-- An accepted run of the leg's entry publishes the state after and ClosingBook's 17 words, and everything in `EntryValid`
holds: the terms, both openings of the state, the guards of the operation, the child's words, the three notes pushed onto the
frontier, the window of anchors, and the two insertions into the nullifiers' tree, one after the other. -/
theorem book_entry_sound {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    Published mem 0 0 [] r.ret ∧
      EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0) := by
  refine entry_region (Post := fun o => Published mem 0 0 [] o ∧ EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0))
    run id ok fun V es carry => ?_
  have hargs : (dwAt 6).v V = dgAt r.carry 4 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 4 (by decide), ← carry 5 (by decide), ← carry 6 (by decide), ← carry 7 (by decide)]
  have hpre : (dwAt 2).v V = dgAt r.carry 0 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 0 (by decide), ← carry 1 (by decide), ← carry 2 (by decide), ← carry 3 (by decide)]
  rw [← hargs, ← hpre]
  exact entry_bwp hs hp htbl (book_path hp) (book_tx hs)

/-- `book_entry_sound` of the machine's own permutation. The table of empty roots in the book is that permutation's. -/
theorem machine_entry_sound {dom : UInt8} {r : SRec} (hs : IsComp H Q (realSponge 12 dom)) (run : BookSem book mem (realSponge 12 dom) r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    Published mem 0 0 [] r.ret ∧
      EntryValid H Q (keccakPerm 12) (BookSem book mem (realSponge 12 dom)) mem (dgAt r.carry 4) (dgAt r.carry 0) :=
  book_entry_sound hs (isPerm_real 12 dom) emptyTable_valid run id ok

/-- With the D12 registration the wide descriptor cannot be selected and
three pushes leave the count strictly inside the narrow representation. -/
theorem EntryValid.d12 {args pre : Dg} (v : EntryValid H Q P C mem args pre)
    (disabled : recAt mem 30#64 = d12Only) :
    dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = recAt mem 14#64 ∧
      (mem 16#64).1.toNat + 3 < 4 ^ initialDepth := by
  have room := v.narrowRoom disabled
  have enough : 4 ≤ 4 ^ initialDepth := by unfold initialDepth; decide
  exact ⟨v.childDescOk.resolve_right (fun h => by have := h.2; omega), by omega⟩

#tooth tooth_d12_last_carry :
    ∀ {args pre : Dg}, EntryValid H Q P C mem args pre → recAt mem 30#64 = d12Only →
      (mem 16#64).1.toNat ≠ 4 ^ initialDepth - 3 := by
  intro _ _ v disabled
  have := (v.d12 disabled).2
  omega

#assert_std_axioms EntryValid.d12 tooth_d12_last_carry

/-- A registration by the D12 terms, with a concrete alternative if a
different terms opening produced the same digest. The descriptor name
alone imposes no bound on how many leaves the frontier may contain. -/
theorem registered_d12 {r : SRec} {vk desc : Dg} {dom : UInt8}
    (hs : IsComp H Q (realSponge 12 dom)) (run : BookSem book mem (realSponge 12 dom) r)
    (id : r.region = 9#64) (ok : r.status = 0#64)
    (pin : dgAt r.carry 4 = MaspTerms.commit H ⟨vk, desc, d12Only⟩) :
    let actual : MaspTerms := ⟨recAt mem 28#64, recAt mem 14#64, recAt mem 30#64⟩
    (actual ≠ ⟨vk, desc, d12Only⟩ ∧ actual.commit H = MaspTerms.commit H ⟨vk, desc, d12Only⟩) ∨
    (dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = desc ∧
     (mem 16#64).1.toNat + 3 < 4 ^ initialDepth) := by
  intro actual
  obtain ⟨_, v⟩ := machine_entry_sound hs run id ok
  by_cases e : actual = ⟨vk, desc, d12Only⟩
  · have d : recAt mem 14#64 = desc := congrArg MaspTerms.pool5Desc e
    have marker : recAt mem 30#64 = d12Only := congrArg MaspTerms.wideDesc e
    exact .inr ⟨(v.d12 marker).1.trans d, (v.d12 marker).2⟩
  · exact .inl ⟨e, v.termsCommit.trans pin⟩

#assert_std_axioms registered_d12

open PanZk.Pool.GlobalNullifiers.Located
  (Edit Accepted after gapsOf CollisionAmong edits_located spent_twice_located)

-- MASP's frontier starts four cells earlier than the Pool5 leg's. The
-- siblings here come from this book's two runs, at proofAt and proofAt + runCells.
/-- The two nullifiers that an accepted entry spends: the keys of the child's words. -/
def spentKey (P : Permutation) (mem : Heap) (second : Bool) : Nat :=
  let S := heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)
  d50Val (keySpec P (dgS S (nameWords + if second then 12 else 8)))

/-- The two insertions that the heap shows, in trees of depths `d` and `d'`. -/
def shownPair (P : Permutation) (mem : Heap) (d d' : Nat) : List (Edit D50) :=
  [shownEdit mem proofAt d (spentKey P mem false), shownEdit mem (proofAt + runCells) d' (spentKey P mem true)]

/-- The published state after has the nullifiers' tree `t`. -/
def PublishesTree (P : Permutation) (mem : Heap) (t : VState D50) : Prop :=
  let n3 := (mem 16#64).1 + 1#64 + 1#64 + 1#64
  let (_, postTree) := frontierSpec P mem (BitVec.ofNat 64 postAt) n3
  let full := decide ((mem 16#64).2 = BitVec.ofNat 64 256)
  let newBase := if full then BitVec.ofNat 64 anchorsAt + 2#64 else BitVec.ofNat 64 anchorsAt
  let count := if full then (mem 16#64).2 else (mem 16#64).2 + 1#64
  viewSpec P mem postTree (BitVec.ofNat 64 t.depth) t.root (BitVec.ofNat 64 t.next)
    newBase count (mem 19#64).1 (mem 19#64).2 (mem 18#64).2 (readD50 mem 24#64) = recAt mem 32#64

/-- An accepted entry has let its two insertions through, from the tree of the state before to the one it publishes. -/
theorem book_entry_accepted {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (htbl : EmptyTableValid P)
    (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    ∃ d d' u, Accepted (gapLeaf P) (pair P 27) MAX_400 maxDepth
        ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩ (shownPair P mem d d') u ∧ PublishesTree P mem u := by
  have ⟨_, hv⟩ := book_entry_sound hs hp htbl run id ok
  obtain ⟨mid, last, h1, h2, hpost⟩ := hv.nullifiersAndPostOk
  exact ⟨_, _, last, Accepted.append h1 h2, hpost⟩

/-- **The nullifiers of an accepted entry are new, and the state it publishes is that of the honest tree which has them.** `G` is
the honest tree of the nullifiers `hist` spent so far, and the state before is of it. The other case is a collision between two
of the inputs that hashing `G`, the trees made of it and the paths shown in the heap takes. -/
theorem book_entry_global_nullifiers_sound {r : SRec} {hist : List Nat} {G : GState}
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (htbl : EmptyTableValid P)
    (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (hpre : G.toV (gapLeaf P) (pair P 27) = ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩) :
    ∃ d d', let es := shownPair P mem d d'
      (Inv MAX_400 startDepth maxDepth (hist ++ [spentKey P mem false, spentKey P mem true]) (after G es) ∧
        PublishesTree P mem ((after G es).toV (gapLeaf P) (pair P 27))) ∨
      CollisionAmong (gapLeaf P) (pair P 27) (gapsOf G es) (Located.pairsOf (gapLeaf P) (pair P 27) G es) := by
  obtain ⟨d, d', u, acc, pub⟩ := book_entry_accepted hs hp htbl run id ok
  rw [← hpre] at acc
  refine ⟨d, d', ?_⟩
  rcases edits_located _ inv acc with ⟨i, e⟩ | c
  · exact .inl ⟨i, e ▸ pub⟩
  · exact .inr c

/-- An entry that spends a nullifier of `hist`, or one nullifier twice, is accepted only with such a collision. -/
theorem book_entry_spent_twice {r : SRec} {hist : List Nat} {G : GState}
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (htbl : EmptyTableValid P)
    (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (hpre : G.toV (gapLeaf P) (pair P 27) = ⟨(mem 17#64).1.toNat, readD50 mem 20#64, (mem 17#64).2.toNat⟩)
    (twice : spentKey P mem false ∈ hist ∨ spentKey P mem true ∈ hist ∨ spentKey P mem false = spentKey P mem true) :
    ∃ d d', let es := shownPair P mem d d'
      CollisionAmong (gapLeaf P) (pair P 27) (gapsOf G es) (Located.pairsOf (gapLeaf P) (pair P 27) G es) := by
  obtain ⟨d, d', u, acc, _⟩ := book_entry_accepted hs hp htbl run id ok
  rw [← hpre] at acc
  refine ⟨d, d', spent_twice_located inv acc fun nd => ?_⟩
  simp only [shownPair, shownEdit, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false] at nd
  rcases twice with h | h | h
  · exact nd.2.2 _ h _ (.inl rfl) rfl
  · exact nd.2.2 _ h _ (.inr rfl) rfl
  · exact nd.2.1.1 h

#assert_std_axioms book_entry_accepted book_entry_global_nullifiers_sound book_entry_spent_twice

end Entry

#assert_std_axioms Spent.of_reads rightsSaltLoop_trace path_region book_path book_tx rightsM_bwp transitionM_bwp entry_bwp entry_region book_entry_sound machine_entry_sound

end PanZk.Zkvm.SolanaSquared.MaspLeg
