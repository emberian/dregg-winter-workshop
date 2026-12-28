-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5LegTable
import PanZk.Zkvm.SolanaSquaredCredentialLeg
import Dsig.Tooth

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof returnedWords)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified hiding_machine_sound)
open Dsig.Spine (BinPcsShape)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SortedGapNft
open PanZk.Zkvm.SortedGapNftSlabEmit (upPath upPath_eq)
open PanZk.Pool.GlobalNullifiers
open PanZk.Pool.GlobalNullifiers.Located (Edit Accepted after gapsOf pairsOf CollisionAmong edits_located spent_twice_located)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## 7. Full entry refinement (`transitionM_bwp`, `entry_bwp`, `book_entry_sound`) -/

section Entry

attribute [local irreducible] hash32FramedSpec rawSpec absorbSpec chunksSpec frontierSpec viewSpec frontierPushSpec
  frontierRootSpec keySpec

variable {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap} {sponge : SpongeRel}
  {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Public outputs in ClosingBook order, with the token selector restricted
to Pay by transitionM. The signed deltas use the VM's word representation. -/
def expected (mem : Heap) : List Word :=
  let op := (mem 7#64).1
  let token := (mem 7#64).2
  let amount := (mem 8#64).1
  let fee := (mem 8#64).2
  let gain := 0#64 - (if op = 0#64 then 0#64 else if op = 1#64 then amount + fee else amount)
  [op, if token ≠ 0#64 then 0#64 else gain, if token ≠ 0#64 then gain else 0#64] ++
    (recAt mem 0#64).words ++ [(mem 6#64).1, (mem 6#64).2] ++ (recAt mem 2#64).words ++ (recAt mem 4#64).words

theorem expected_length (mem : Heap) : (expected mem).length = 17 := rfl

def Published : RegionContract := fun mem _ _ _ ret =>
  recAt mem (mem ret).1 = recAt mem 32#64 ∧ outputs mem (mem ret).2 17 = expected mem

/-- Complete semantic postcondition discharged by `transitionM` on arena `mem`
for public arguments `args` and pre-state root `pre`. -/
structure EntryValid (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop)
    (mem : Heap) (args pre : Dg) : Prop where
  assetPos : 0 < (mem 9#64).2.toNat
  smallNeZero : recAt mem 14#64 ≠ Dg.zero
  narrowRoom : recAt mem 30#64 = Dg.zero → (mem 16#64).1.toNat ≤ 4 ^ initialDepth - 4
  termsCommit : PoolTerms.commit H ⟨(mem 9#64).2, recAt mem 28#64, recAt mem 14#64, recAt mem 30#64, recAt mem 34#64, recAt mem 36#64⟩ = args
  termsChain : ChainIn H Q Dg.zero [⟨tagPool5Leg, (mem 9#64).2, 16, 40⟩, recAt mem 28#64, recAt mem 14#64, recAt mem 30#64, recAt mem 34#64, recAt mem 36#64]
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
  opKindLt : (mem 7#64).1.toNat < 3
  payTokenBound : (mem 7#64).2.toNat ≤ 1
  nonPayZeroToken : (mem 7#64).1 ≠ 2#64 → (mem 7#64).2 = 0#64
  exitGuards : (mem 7#64).1 = 1#64 →
    (mem 8#64).1.toNat < amountLimit ∧ (mem 8#64).2.toNat < amountLimit ∧
    0 < ((mem 8#64).1 + (mem 8#64).2).toNat ∧ ((mem 8#64).1 + (mem 8#64).2).toNat < amountLimit
  payGuards : (mem 7#64).1 = 2#64 → 0 < (mem 8#64).1.toNat ∧ (mem 8#64).1.toNat < amountLimit
  renewGuards : (mem 7#64).1 = 0#64 → (mem 8#64).1 = 0#64 ∧ (mem 8#64).2 = 0#64
  txBinding : ((mem 7#64).1 = 0#64 ∨ (mem 7#64).1 = 1#64) →
    expectedTxSpec H (recAt mem 12#64) (recAt mem 10#64) (mem 8#64).1 (mem 7#64).1 (recAt mem 2#64) = recAt mem 0#64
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
    let pubAsset : Dg := ⟨if (mem 7#64).2 ≠ 0#64 then (mem 9#64).2 else 0#64, 0#64, 0#64, 0#64⟩
    let bnd := bindingSpec P (recAt mem 4#64) (recAt mem 2#64) (recAt mem 10#64) (recAt mem 0#64) op (mem 8#64).1 (mem 8#64).2
    dgS S (nameWords + 0) = recAt mem (BitVec.ofNat 64 anchorsAt + ((mem 18#64).1 <<< (1 : UInt8).toNat)) ∧
    dgS S (nameWords + 4) = scopeSpec P (recAt mem 4#64) (recAt mem 2#64) ∧
    dgS S (nameWords + 8) ≠ Dg.zero ∧
    dgS S (nameWords + 12) ≠ Dg.zero ∧
    dgS S (nameWords + 8) ≠ dgS S (nameWords + 12) ∧
    dgS S (nameWords + 16) ≠ Dg.zero ∧
    dgS S (nameWords + 20) ≠ Dg.zero ∧
    dgS S (nameWords + 24) ≠ Dg.zero ∧
    dgS S (nameWords + 28) = pubAsset ∧
    S (nameWords + 32) = pubOut ∧
    dgS S (nameWords + 33) = bnd ∧
    dgS S (nameWords + 37) = bnd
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
      ShownAt P mem (proofAt + 330) mid (d50Val (keySpec P (dgS S (nameWords + 12)))) last ∧
      viewSpec P mem postTree (BitVec.ofNat 64 last.depth) last.root (BitVec.ofNat 64 last.next)
        newBase count (mem 19#64).1 (mem 19#64).2 (mem 18#64).2 (readD50 mem 24#64) = recAt mem 32#64

set_option maxHeartbeats 12000000 in
theorem transitionM_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C)
    {tx account inst post : DW} {opKind payToken amt0 fee outExit pubOut : Wire}
    {isRenew isExit isTokenPay : W .mask}
    (htx : tx.Lt n) (hacc : account.Lt n) (hinst : inst.Lt n) (hpost : post.Lt n)
    (hop : opKind.id < n) (hpt : payToken.id < n) (hamt : amt0.id < n) (hfee : fee.id < n)
    (hoex : outExit.id < n) (hpout : pubOut.id < n)
    (hren : isRenew.id < n) (hext : isExit.id < n) (htok : isTokenPay.id < n)
    (etx : tx.v V = recAt mem 0#64) (eacc : account.v V = recAt mem 2#64)
    (einst : inst.v V = recAt mem 4#64) (epost : post.v V = recAt mem 32#64)
    (eop : V opKind.id = (mem 7#64).1) (ept : V payToken.id = (mem 7#64).2)
    (eamt : V amt0.id = (mem 8#64).1) (efee : V fee.id = (mem 8#64).2)
    (eoex : V outExit.id = V amt0.id + V fee.id)
    (epout : V pubOut.id = if V opKind.id = 0#64 then 0#64 else if V opKind.id = 1#64 then V amt0.id + V fee.id else V amt0.id)
    (eren : (V isRenew.id).getLsbD 0 = decide (V opKind.id = 0#64))
    (eext : (V isExit.id).getLsbD 0 = decide (V opKind.id = 1#64))
    (etok : (V isTokenPay.id).getLsbD 0 = decide (V payToken.id ≠ 0#64)) :
    SemBWP mem sponge C V g true n es
      (transitionM tx account inst post opKind payToken amt0 fee outExit pubOut isRenew isExit isTokenPay)
      (fun _ m _ => n ≤ m ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) := by
  unfold transitionM k
  bstep zero hzero
  bstep one hone
  let z : DW := ⟨zero, zero, zero, zero⟩
  have hzz : z.v V = Dg.zero := by simp [z, DW.v, hzero, Dg.zero]
  have hzlt : z.Lt _ := ⟨by omega, by omega, by omega, by omega⟩
  bstep k9 hk9; bstep ca hca
  bstep k10 hk10; refine (readD_bwp (by omega)).step ?_
  intro recipient _ _ _ ⟨_, hrecLt, hrecip⟩
  replace hrecip := hrecip rfl
  bstep k12 hk12; bfrag readD_bwp (by omega) with salt hsalt
  bstep k14 hk14; bfrag readD_bwp (by omega) with smallDesc hsmallDesc
  bstep k30 hk30; bfrag readD_bwp (by omega) with wideDesc hwideDesc
  bstep k34 hk34; bfrag readD_bwp (by omega) with venue hvenue
  bstep k36 hk36; bfrag readD_bwp (by omega) with selfDesc hselfDesc
  bstep k16 hk16; bstep nn hnn
  bstep k17 hk17; bstep dn hdn
  bstep k18 hk18; bstep ap hap
  bstep k19 hk19; bstep res hres
  bstep k20 hk20
  refine (readNode_bwp (by omega)).step ?_
  intro root _ _ _ ⟨_, hroot, hrootCan, hrootVal⟩
  bstep k24 hk24
  refine (readNode_bwp (by omega)).step ?_
  intro pending _ _ _ ⟨_, hpend, hpendCan, hpendVal⟩
  bstep k28 hk28; bfrag readD_bwp (by omega) with vk hvk
  bstep uAsset hassetPos
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hsmallNz⟩
  bfrag eqDM'_bwp (by dlt) (hzlt.mono (by omega)) with noWide hnoWide
  bstep knarrow hknarrow
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnarrow⟩
  bstep ktag hktag; bstep ksd hksd; bstep kmd hkmd
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with terms hterms
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, htermsEq⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hpresBd⟩
  bstep k256 hk256
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnBd⟩
  bstep uIdx hidxLt
  bstep kcap3 hkcap3
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hnextBd⟩
  bstep kfront hkfront
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro fr0 _ _ _ ⟨_, hleft0, hpreTree, hfr0v⟩
  rcases fr0 with ⟨left0, preTree⟩
  dsimp only at hleft0 hpreTree hfr0v ⊢
  bstep kanc hkanc
  refine (viewM_bwp hp (hpreTree.mono (by omega)) (t := ⟨dn.1, root, dn.2⟩)
    (base := kanc) (nW := nn.2) (reserve0 := res.1) (reserve1 := res.2) (present := ap.2)
    ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro preV _ _ _ ⟨_, hpreV, hpreVv⟩
  refine (sameD_bwp hpreV (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpreEq⟩
  -- Operation guards
  bstep k3 hk3
  bstep uOp hopLt
  bstep k2 hk2
  bstep isPay hisPay
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hptBd⟩
  bstep notPay hnotPay
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hnonPayZero⟩
  bstep klim hklim
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex2⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hex3⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hex4⟩
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hpay1⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hpay2⟩
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hren1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hren2⟩
  bstep pubAssetW0 hpubAssetW0
  let pubAsset : DW := ⟨pubAssetW0, zero, zero, zero⟩
  -- Transaction digest
  bstep keight hkeight
  bfrag hashD_bwp hs (by dlt) (hzlt.mono (by omega)) with hd1 hhd1
  bfrag hashD_bwp hs (hzlt.mono (by omega)) (by dlt) with hd2 hhd2
  bfrag hashD_bwp hs (by dlt) (by dlt) with exitDue hexitDue
  bfrag muxD_bwp (by omega) (by dlt) (hzlt.mono (by omega)) with txDue htxDue
  bfrag hashD_bwp hs (by dlt) (by dlt) with hstx hhstx
  bfrag chainM_bwp hs _ (hzlt.mono (by omega)) (by dall) with expTx hexpTx
  bstep renOrEx hrenOrEx
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (sameD_bwp (by dlt) (htx.mono (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, htxEq⟩
  -- Scope & binding
  refine (hash32FramedM_bwp hp "solana-squared.shielded-scope/v1" (parts := [(32, inst.wires), (32, account.wires)])
    (fun p hp' x hx => by
      obtain ⟨hi1, hi2, hi3, hi4⟩ := hinst
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> omega
      · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> omega)).step ?_
  intro sc _ _ _ ⟨_, hsc, hvsc⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-renew/v1" (parts := [(32, sc.wires)])
    (fun p hp' x hx => by
      have ⟨hs1, hs2, hs3, hs4⟩ := hsc
      simp at hp'; subst hp'
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega)).step ?_
  intro bRenew _ _ _ ⟨_, hbRenew, hvbRenew⟩
  refine (hash32FramedM_bwp hp "solana-squared.shielded-exit/v1"
    (parts := [(32, sc.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]) ?_).step ?_
  · have ⟨hs1, hs2, hs3, hs4⟩ := hsc
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hrecLt
    intro p hp' x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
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
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    · simp at hx; subst hx; omega
  intro bPay _ _ _ ⟨_, hbPay, hvbPay⟩
  bfrag muxD_bwp (by omega) (hbExit.mono (by omega)) hbPay with bEP hbEP
  bfrag muxD_bwp (by omega) (hbRenew.mono (by omega)) (by dlt) with bnd hbnd
  -- Invoke TransparentMachine region 0 on childBase
  bstep uChild hchildPos
  refine (childM_bwp (by omega)).step ?_
  intro out _ _ _ ⟨_, houtId, hchEven, hchLow, hchCall, houtVal⟩
  bfrag fourM_bwp (by omega) 0 0 with p5Desc hp5Desc
  bfrag eqDM'_bwp (by dlt) (by dlt) with wide hwide
  bfrag eqDM'_bwp (by dlt) (by dlt) with isSm hisSm
  bstep descOk hdescOk
  bstep uDesc hdescReq
  bstep kinit4 hkinit4
  refine bwp_whenW_bind (by omega) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hwideGe⟩
  -- Bind all 37 public words + 4 context words
  bfrag fourM_bwp (by omega) nameWords 0 with anchor hanchor
  bfrag fourM_bwp (by omega) nameWords 4 with scOut hscOut
  refine (sameD_bwp (hsc.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hscSame⟩
  bfrag fourM_bwp (by omega) nameWords 8 with nf0 hnf0
  bfrag fourM_bwp (by omega) nameWords 12 with nf1 hnf1
  bfrag fourM_bwp (by omega) nameWords 16 with cm0 hcm0
  bfrag fourM_bwp (by omega) nameWords 20 with cm1 hcm1
  bfrag fourM_bwp (by omega) nameWords 24 with cm2 hcm2
  bfrag fourM_bwp (by omega) nameWords 28 with paOut hpaOut
  refine (sameD_bwp (⟨by dsimp [pubAsset]; omega, by dsimp [pubAsset]; omega,
    by dsimp [pubAsset]; omega, by dsimp [pubAsset]; omega⟩ : pubAsset.Lt _) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hpaSame⟩
  bfrag wordM_bwp (by omega) (nameWords + 32) with poOut hpoOut
  bstep uPo hpoSame
  bfrag fourM_bwp (by omega) nameWords 33 with b33 hb33
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb33Same⟩
  bfrag fourM_bwp (by omega) nameWords 37 with b37 hb37
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hb37Same⟩
  -- Nullifiers distinct and nonzero, anchor in window
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf0Nz⟩
  refine (neZeroD_bwp (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro _ _ _ _ ⟨_, hnf1Nz⟩
  bfrag eqDM'_bwp (by dlt) (by dlt) with nfEq hnfEq
  bstep nfNe hnfNe
  bstep uNfDist hnfDist
  bstep shIdx hshIdx
  bstep ancPtr hancPtr
  bfrag readD_bwp (by omega) with ancCell hancCell
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hancSame⟩
  -- Dynamic-depth frontier push x3 + post frontier + newRoot
  refine (frontierPushM_bwp hp (by omega) (hleft0.mono (by omega)) (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp1 _ _ _ ⟨_, hn1, hl1, hcm0Nz, hfp1v⟩
  rcases fp1 with ⟨n1W_, left1⟩
  dsimp only at hn1 hl1 hfp1v ⊢
  refine (frontierPushM_bwp hp hn1 hl1 (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp2 _ _ _ ⟨_, hn2, hl2, hcm1Nz, hfp2v⟩
  rcases fp2 with ⟨n2W_, left2⟩
  dsimp only at hn2 hl2 hfp2v ⊢
  refine (frontierPushM_bwp hp hn2 hl2 (by dlt) (hzlt.mono (by omega)) hzz).step ?_
  intro fp3 _ _ _ ⟨_, hn3, hl3, hcm2Nz, hfp3v⟩
  rcases fp3 with ⟨n3W_, left3⟩
  dsimp only at hn3 hl3 hfp3v ⊢
  bstep kpost hkpost
  refine (frontierM_bwp hp (by omega) (by omega) (hzlt.mono (by omega)) hzz).step ?_
  intro frPost _ _ _ ⟨_, hclaimed, hpostTree, hfrPostv⟩
  rcases frPost with ⟨claimed, postTree⟩
  dsimp only at hclaimed hpostTree hfrPostv ⊢
  refine (sameGridM_bwp (left3.toList.zip claimed.toList) ?_).step ?_
  · rintro ⟨ra, rb⟩ hp'
    have ⟨h1, h2⟩ := List.of_mem_zip hp'
    obtain ⟨i, hi, e1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h1)
    obtain ⟨j, hj, e2⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h2)
    subst e1 e2
    exact ⟨fun k hk => DW.Lt.mono (hl3 i hi k hk) (by omega), fun k hk => DW.Lt.mono (hclaimed j hj k hk) (by omega)⟩
  intro _ _ _ _ ⟨_, hgridEq⟩
  refine (frontierRootM_bwp hp (by omega) (hl3.mono (by omega)) (hzlt.mono (by omega)) hzz).step ?_
  intro newRoot _ _ _ ⟨_, hnewRoot, hnewRootv⟩
  bstep shN hshN
  bstep newAncPtr hnewAncPtr
  bfrag readD_bwp (by omega) with newAncCell hnewAncCell
  refine (sameD_bwp (hnewRoot.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, hnewAncSame⟩
  -- Anchor window FIFO shift
  bstep k256b hk256b
  bstep fullW hfullW
  bstep base2 hbase2
  bstep newBase hnewBase
  bstep n1W hn1W
  bstep countW hcountW
  -- Two sequential GlobalNullifiers insertions
  refine (insertM_bwp hp htbl hpath proofAt ⟨by dsimp; omega, hroot.mono (by omega), by dsimp; omega⟩ (by dlt)).step ?_
  intro first _ _ _ ⟨_, hfirst, hins1⟩
  refine (insertM_bwp hp htbl hpath (proofAt + 330) hfirst (by dlt)).step ?_
  intro last _ _ _ ⟨_, hlast, hins2⟩
  -- Post View commitment
  refine (viewM_bwp hp (hpostTree.mono (by omega)) hlast (by omega) (by omega) (by omega) (by omega) (by omega) (hpend.mono (by omega))).step ?_
  intro postState _ _ _ ⟨_, hpostState, hpostStatev⟩
  refine (sameD_bwp hpostState (hpost.mono (by omega))).weaken ?_
  intro _ m _ _ ⟨_, hpostEq⟩
  -- Collect every obligation into EntryValid
  have hc9_1 : V ca.1.id = (mem 9#64).1 := by rw [hca.1]; dsimp only [W.toConsPtr]; rw [hk9]
  have hc9_2 : V ca.2.id = (mem 9#64).2 := by rw [hca.2]; dsimp only [W.toConsPtr]; rw [hk9]
  have hr10 : recipient.v V = recAt mem 10#64 := by rw [hrecip, hk10]
  have hs12 : salt.v V = recAt mem 12#64 := by rw [hsalt, hk12]
  have hsd14 : smallDesc.v V = recAt mem 14#64 := by rw [hsmallDesc, hk14]
  have hwd30 : wideDesc.v V = recAt mem 30#64 := by rw [hwideDesc, hk30]
  have hve34 : venue.v V = recAt mem 34#64 := by rw [hvenue, hk34]
  have hse36 : selfDesc.v V = recAt mem 36#64 := by rw [hselfDesc, hk36]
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
  have htagv : DW.v V ⟨ktag, ca.2, ksd, kmd⟩ = ⟨tagPool5Leg, (mem 9#64).2, 16#64, 40#64⟩ := by
    simp only [DW.v, hktag, hc9_2, hksd, hkmd]; rfl
  have wm : ∀ x : DW, x.wires.map (fun w => V w.id) = (x.v V).words := fun _ => rfl
  refine ⟨by omega, ?_⟩
  refine {
    assetPos := by simpa [hzero, hc9_2] using hassetPos
    smallNeZero := by rwa [← hsd14]
    narrowRoom := fun h0 => by
      have hon : (V noWide.id).getLsbD 0 = true := by
        rw [hnoWide, maskOf_getLsbD_zero]
        exact decide_eq_true (hwd30.trans (h0.trans hzz.symm))
      have h1 := hnarrow (by simp [hon])
      have hk_nat : (BitVec.ofNat 64 (4 ^ initialDepth - 4)).toNat = 4 ^ initialDepth - 4 := by
        unfold initialDepth; decide
      simpa [hknarrow, hn16_1, hk_nat] using h1
    termsCommit := by
      have h := hterms.1.symm.trans (htermsEq rfl)
      simp only [List.map_cons, List.map_nil, hzz', htagv, hvk28, hsd14, hwd30, hve34, hse36] at h
      exact h
    termsChain := by
      have h := hterms.2
      simp only [List.map_cons, List.map_nil, hzz', htagv, hvk28, hsd14, hwd30, hve34, hse36] at h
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
    payTokenBound := by simpa [hone, ept] using hptBd rfl
    nonPayZeroToken := fun hne => by
      have hon : (true && (V notPay.id).getLsbD 0) = true := by
        rw [hnotPay, hisPay, maskOf_not_eq, maskOf_getLsbD_zero, hk2, eop]; simp [hne]
      simpa [ept, hzero] using hnonPayZero hon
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
        rw [hisPay, maskOf_getLsbD_zero, hk2, eop, hpy]; rfl
      have hlim_nat : (BitVec.ofNat 64 amountLimit).toNat = amountLimit := by unfold amountLimit; decide
      exact ⟨by simpa [hzero, eamt] using hpay1 hon, by simpa [eamt, hklim, hlim_nat] using hpay2 hon⟩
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
        simp only [bindingSpec, hbnd, hbEP, eren, eext, eop, hbr, hbe, hbp, hsc_eq, decide_eq_true_eq]
      have hpa_eq : pubAsset.v V = ⟨if (mem 7#64).2 ≠ 0#64 then (mem 9#64).2 else 0#64, 0#64, 0#64, 0#64⟩ := by
        simp only [pubAsset, DW.v, hpubAssetW0, etok, ept, hc9_2, hzero, decide_eq_true_eq]
      have hne_nf : nf0.v V ≠ nf1.v V := by
        rw [hnfNe, hnfEq, maskOf_not_eq, maskOf_getLsbD_zero] at hnfDist
        simpa using hnfDist
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := (hancSame rfl).symm.trans hanchor
        simpa [hancCell, hancPtr, hshIdx, hkanc, ha18_1, hout'] using h.symm
      · have h := (hscSame rfl).symm.trans hsc_eq
        simpa [hscOut, hout'] using h
      · simpa [hnf0, hout'] using hnf0Nz
      · simpa [hnf1, hout'] using hnf1Nz
      · simpa [hnf0, hnf1, hout'] using hne_nf
      · simpa [hcm0, hout'] using hcm0Nz
      · simpa [hcm1, hout'] using hcm1Nz
      · simpa [hcm2, hout'] using hcm2Nz
      · have h := (hpaSame rfl).symm.trans hpa_eq
        simpa [hpaOut, hout'] using h
      · have h := hpoSame.symm.trans (epout.trans (by rw [eop, eamt, efee]))
        simpa [hpoOut, hout'] using h
      · have h := (hb33Same rfl).symm.trans hbnd_eq
        simpa [hb33, hout'] using h
      · have h := (hb37Same rfl).symm.trans hbnd_eq
        simpa [hb37, hout'] using h
    frontierUpdated := by
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
      have e0 : frontierSpec P mem (BitVec.ofNat 64 frontAt) (mem 16#64).1 = (Grid.val V left0, preTree.val V) := by
        rw [← hkfront, ← hn16_1]; exact hfr0v.symm
      have e1 := hfp1v.symm
      rw [hcm0, hout', hn16_1] at e1
      have e2 := hfp2v.symm
      rw [hcm1, hout'] at e2
      have e3 := hfp3v.symm
      rw [hcm2, hout'] at e3
      have e4 : frontierSpec P mem (BitVec.ofNat 64 postAt) (V n3W_.id) = (Grid.val V claimed, postTree.val V) := by
        rw [← hkpost]; exact hfrPostv.symm
      simp only [e0, e1, e2, e3, e4]
      refine ⟨?_, ?_⟩
      · intro p hp' q hq'
        have hzip : (Grid.val V left3).toList.zip (Grid.val V claimed).toList =
            (left3.toList.zip claimed.toList).map (fun r => (r.1.map (DW.v V), r.2.map (DW.v V))) := by
          simp only [Grid.val, Array.toList_map, List.zip_map]; rfl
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
      have hout' : V out.id = (mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2 := by rw [houtVal, hc9_1]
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
      · simpa [Tree.toV, hd17_1, hrt20, hd17_2, hnf0, hout'] using hins1
      · simpa [Tree.toV, hnf1, hout'] using hins2
      · have hpv := hpostStatev.symm.trans ((hpostEq rfl).trans epost)
        have hd_bv : BitVec.ofNat 64 (last.toV V).depth = V last.depth.id := by
          simp [Tree.toV]
        have hn_bv : BitVec.ofNat 64 (last.toV V).next = V last.next.id := by
          simp [Tree.toV]
        simpa [hd_bv, hn_bv, Tree.toV, hpostTree_eq, hnb_eq, hcnt_eq, hr19_1, hr19_2, ha18_2, hpd24] using hpv
  }

set_option maxHeartbeats 6000000 in
/-- What the entry publishes, beside whatever its checks establish. -/
theorem entry_frame {T : Prop} (h10 : 10 ≤ n)
    (checks : ∀ {n' : Nat} {es' : ESt} {tx account inst post : DW} {opKind payToken amt0 fee outExit pubOut : Wire}
      {isRenew isExit isTokenPay : W .mask}, 10 ≤ n' →
      tx.Lt n' → account.Lt n' → inst.Lt n' → post.Lt n' →
      opKind.id < n' → payToken.id < n' → amt0.id < n' → fee.id < n' → outExit.id < n' → pubOut.id < n' →
      isRenew.id < n' → isExit.id < n' → isTokenPay.id < n' →
      tx.v V = recAt mem 0#64 → account.v V = recAt mem 2#64 → inst.v V = recAt mem 4#64 → post.v V = recAt mem 32#64 →
      V opKind.id = (mem 7#64).1 → V payToken.id = (mem 7#64).2 → V amt0.id = (mem 8#64).1 → V fee.id = (mem 8#64).2 →
      V outExit.id = V amt0.id + V fee.id →
      V pubOut.id = (if V opKind.id = 0#64 then 0#64 else if V opKind.id = 1#64 then V amt0.id + V fee.id else V amt0.id) →
      (V isRenew.id).getLsbD 0 = decide (V opKind.id = 0#64) →
      (V isExit.id).getLsbD 0 = decide (V opKind.id = 1#64) →
      (V isTokenPay.id).getLsbD 0 = decide (V payToken.id ≠ 0#64) →
      SemBWP mem sponge C V g true n' es'
        (transitionM tx account inst post opKind payToken amt0 fee outExit pubOut isRenew isExit isTokenPay)
        (fun _ _ _ => T)) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ => Published mem 0 0 [] (V r.id) ∧ T) := by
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
  bstep token htoken
  bstep total htotal
  bstep paid hpaid
  bstep pubOut hout
  bstep neg hneg
  bstep d0 hd0
  bstep d1 hd1
  have txe : tx.v V = recAt mem 0#64 := by rw [etx rfl, etxp]
  have ke : account.v V = recAt mem 2#64 := by rw [ekey rfl, ekp]
  have ie : inst.v V = recAt mem 4#64 := by rw [einst rfl, eip]
  have pe : post.v V = recAt mem 32#64 := by rw [epost rfl, esp]
  dsimp only [W.toConsPtr] at hp6 hop hvals
  rw [ha6] at hp6
  rw [ha7] at hop
  rw [ha8] at hvals
  refine (checks (by omega)
    (txlt.mono (by omega)) (acclt.mono (by omega)) (instlt.mono (by omega)) (postlt.mono (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    txe ke ie pe hop.1 hop.2 hvals.1 hvals.2 htotal
    (by rw [hout, hpaid, htotal, hrenew, hexit, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hz, hone]; simp)
    (by rw [hrenew, maskOf_getLsbD_zero, hz])
    (by rw [hexit, maskOf_getLsbD_zero, hone])
    (by rw [htoken, maskOf_getLsbD_zero])).step ?_
  intro _ _ _ _ hvalid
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
  unfold expected
  rw [← txe, ← ke, ← ie]
  simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hd0, hd1,
    hneg, hout, hpaid, htotal, htoken, hrenew, hexit, maskOf_getLsbD_zero, decide_eq_true_eq,
    hz, hone, hp6.1, hp6.2, hop.1, hop.2, hvals.1, hvals.2]
  rfl

theorem entry_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (hpath : PathCallsChecked P mem C) (h10 : 10 ≤ n) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ =>
      Published mem 0 0 [] (V r.id) ∧ EntryValid H Q P C mem ((dwAt 6).v V) ((dwAt 2).v V)) :=
  entry_frame h10 fun _ tx acc inst post op pt amt fee outExit pubOut renew exit token
      etx eacc einst epost eop ept eamt efee eoex epout eren eext etok =>
    (transitionM_bwp hs hp htbl hpath tx acc inst post op pt amt fee outExit pubOut renew exit token
      etx eacc einst epost eop ept eamt efee eoex epout eren eext etok).weaken fun _ _ _ _ h => h.2

/-- An accepted run of the entry, as the run of its program. -/
theorem book_entry_run {r : SRec} {Post : Word → Prop} (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (h : ∀ (V : Nat → Word) (es : ESt), (∀ i < 8, V (2 + i) = r.carry.getD i 0#64) →
      SemBWP mem sponge (BookSem book mem sponge) V ⟨2 + 8⟩ true (3 + 8) es entryProg (fun o _ _ => Post (V o.id))) :
    Post r.ret :=
  accepted_region (has_of book 11 (by decide) book_ids entryId (SemM.regionC entryId "pool5_entry" 1 8 entryProg) rfl) run id ok h

/-- An accepted run of the leg's entry publishes the state after and ClosingBook's 17 words, and everything in `EntryValid`
holds: the terms, both openings of the state, the guards of the operation, the child's words, the three notes pushed onto the
frontier, the window of anchors, and the two insertions into the nullifiers' tree, one after the other. -/
theorem book_entry_sound {r : SRec} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (htbl : EmptyTableValid P) (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    Published mem 0 0 [] r.ret ∧
      EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0) := by
  refine book_entry_run (Post := fun o => Published mem 0 0 [] o ∧ EntryValid H Q P (BookSem book mem sponge) mem (dgAt r.carry 4) (dgAt r.carry 0))
    run id ok fun V es carry => ?_
  have hargs : (dwAt 6).v V = dgAt r.carry 4 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 4 (by decide), ← carry 5 (by decide), ← carry 6 (by decide), ← carry 7 (by decide)]
  have hpre : (dwAt 2).v V = dgAt r.carry 0 := by
    simp only [dwAt, DW.v, dgAt]
    rw [← carry 0 (by decide), ← carry 1 (by decide), ← carry 2 (by decide), ← carry 3 (by decide)]
  rw [← hargs, ← hpre]
  exact entry_bwp hs hp htbl (fun c hc hrid hok => book_path hp hc hrid hok) (by decide)

/-- `book_entry_sound` of the machine's own permutation. The table of empty roots in the book is that permutation's. -/
theorem machine_entry_sound {dom : UInt8} {r : SRec} (hs : IsComp H Q (realSponge 12 dom)) (run : BookSem book mem (realSponge 12 dom) r)
    (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64) :
    Published mem 0 0 [] r.ret ∧
      EntryValid H Q (keccakPerm 12) (BookSem book mem (realSponge 12 dom)) mem (dgAt r.carry 4) (dgAt r.carry 0) :=
  book_entry_sound hs (isPerm_real 12 dom) emptyTable_valid run id ok

/-- What the entry publishes, whatever the hash and the permutation are. -/
theorem book_publishes {r : SRec} (run : BookSem book mem sponge r) (id : r.region = BitVec.ofNat 64 entryId)
    (ok : r.status = 0#64) :
    recAt mem (mem r.ret).1 = recAt mem 32#64 ∧ outputs mem (mem r.ret).2 17 = expected mem :=
  book_entry_run (Post := Published mem 0 0 []) run id ok fun _ _ _ =>
    (entry_frame (T := True) (by decide) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ _ _ _ _ => trivial⟩).weaken fun _ _ _ _ h => h.1

/-- The two nullifiers that an accepted entry spends: the keys of the child's words. -/
def spentKey (P : Permutation) (mem : Heap) (second : Bool) : Nat :=
  let S := heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)
  d50Val (keySpec P (dgS S (nameWords + if second then 12 else 8)))

/-- The two insertions that the heap shows, in trees of depths `d` and `d'`. -/
def shownPair (P : Permutation) (mem : Heap) (d d' : Nat) : List (Edit D50) :=
  [shownEdit mem proofAt d (spentKey P mem false), shownEdit mem (proofAt + 330) d' (spentKey P mem true)]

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
      CollisionAmong (gapLeaf P) (pair P 27) (gapsOf G es) (pairsOf (gapLeaf P) (pair P 27) G es) := by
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
      CollisionAmong (gapLeaf P) (pair P 27) (gapsOf G es) (pairsOf (gapLeaf P) (pair P 27) G es) := by
  obtain ⟨d, d', u, acc, _⟩ := book_entry_accepted hs hp htbl run id ok
  rw [← hpre] at acc
  refine ⟨d, d', spent_twice_located inv acc fun nd => ?_⟩
  simp only [shownPair, shownEdit, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false] at nd
  rcases twice with h | h | h
  · exact nd.2.2 _ h _ (.inl rfl) rfl
  · exact nd.2.2 _ h _ (.inr rfl) rfl
  · exact nd.2.1.1 h

end Entry

/-! ## 8. Hiding child verification and direct entry corollary -/

/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `Pool5Spend` hiding child of
`Pool5Leg.book`**: any status-0 `childM` call inside `BookSem Pool5Leg.book mem (realSponge 12 dom)`
whose out record returns the pinned `pool5/verifier.desc` digest yields EITHER a `TurboSHAKE12`
descriptor hash collision OR `IsProof child S ∧ HidingVerified c p stmt S`. -/
theorem pool5_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-- **Direct `BookSem` -> `HidingVerified` child proof extraction from `entryId`:**
Given an accepted `entryId` record of `Pool5Leg.book` over `realSponge 12 dom` and the pinned
descriptor `D` (matching either `smallDesc` at cell 14 or `wideDesc` at cell 30, with the latter
additionally proving `4 ^ initialDepth ≤ next`), directly yields EITHER a `TurboSHAKE12` descriptor
collision OR a genuine `IsProof child S ∧ HidingVerified c p stmt S` on the exact returned
`Pool5Spend` statement words. -/
theorem book_entry_hiding_child_sound {H : Comp} {Q : Asked} {P : Permutation} {mem : Heap}
    {dom : UInt8} {r : SRec} {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom)) (htbl : EmptyTableValid P)
    (run : BookSem book mem (realSponge 12 dom) r) (id : r.region = BitVec.ofNat 64 entryId) (ok : r.status = 0#64)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p)
    (hpin : dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 =
      dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    let base := (mem 9#64).1
    let out := (mem (base + 4#64)).2
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  have ⟨_, hv⟩ := book_entry_sound hs hp htbl run id ok
  exact pool5_child_hiding_sound hv.childEven hv.childLow hv.childCall hpin hD hc hwf hsh

/-- **Applying `TransparentMachine` + `TransparentHidingSound` to the `UniformBlindVC` hiding child
of `CredentialLeg.book`**. -/
theorem credential_child_hiding_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem CredentialLeg.book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof CredentialLeg.installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

/-! ## 9. Additional negative `#tooth` refutations -/

/-- A value evicted from the ordered list is unusable unless the same
value occurs again in the retained window. -/
#tooth tooth_stale_anchor :
    ∀ (old new : Dg) (rest : List Dg), old ∉ rest → old ≠ new →
      ∀ i : Nat, (rest ++ [new])[i]? ≠ some old := by
  intro old new rest gone ne i e
  have h := List.mem_of_getElem? e
  simp [gone, ne] at h

/-- Without the `4^20` carry row (i.e., evaluating `frontierRootLoopSpec` alone),
a full tree at `next = 4^20` has zero in every base-4 digit `0..19` and collapses
to the exact same root as an empty tree (`next = 0`), regardless of note history. -/
#tooth tooth_frontier_without_carry_collides_with_empty :
    ∀ (P : Permutation) (left : Array (Array Dg)),
      (frontierRootLoopSpec P left (List.range pool5Depth) Dg.zero Dg.zero (BitVec.ofNat 64 pool5Cap)).1 =
      (frontierRootLoopSpec P #[] (List.range pool5Depth) Dg.zero Dg.zero 0#64).1 := by
  intro P left
  have hloop : ∀ (ls : List Nat) (acc early : Dg) (cur : Word),
      (∀ k < ls.length, (cur >>> (2 * k)) &&& 3#64 = 0#64) →
      (frontierRootLoopSpec P left ls acc early cur).1 =
      (frontierRootLoopSpec P #[] ls acc early 0#64).1 := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _; rfl
    | cons l rest ih =>
      intro acc early cur hzero
      have h0 : cur &&& 3#64 = 0#64 := by simpa using hzero 0 (by simp)
      unfold frontierRootLoopSpec
      simp only [h0, BitVec.zero_and, decide_true, ↓reduceIte,
        show (0#64 : Word) = 1#64 ↔ False by decide,
        show (0#64 : Word) = 3#64 ↔ False by decide, decide_false, Bool.true_or, Bool.false_eq_true]
      apply ih
      intro k hk
      have h1 := hzero (k + 1) (by simp; omega)
      have hsh : ((cur >>> (2 : UInt8).toNat) >>> (2 * k)) = cur >>> (2 * (k + 1)) := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [BitVec.getLsbD_ushiftRight]
        congr 1
        have : (2 : UInt8).toNat = 2 := rfl
        omega
      rw [hsh]
      exact h1
  apply hloop
  intro k hk
  simp only [List.length_range, pool5Depth] at hk
  apply BitVec.eq_of_toNat_eq
  have hcap : (BitVec.ofNat 64 pool5Cap).toNat = 2 ^ 40 := by unfold pool5Cap pool5Depth; decide
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hcap]
  have hdiv : 2 ^ 40 / 2 ^ (2 * k) = 2 ^ (40 - 2 * k) := Nat.pow_div (by omega) (by decide)
  rw [Nat.shiftRight_eq_div_pow, hdiv]
  have hmod4 : 2 ^ (40 - 2 * k) % 4 = 0 := by
    have hge : 2 ≤ 40 - 2 * k := by omega
    have hsplit : 2 ^ (40 - 2 * k) = 4 * 2 ^ (40 - 2 * k - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
    rw [hsplit]; omega
  have hand3 : ∀ m : Nat, m &&& 3 = m % 4 := fun m => by
    have := Nat.and_two_pow_sub_one_eq_mod m 2
    simpa using this
  simpa [hand3] using hmod4

/-- Before the note tree reaches `4^initialDepth = 4^12`, `EntryValid` refuses
any depth-20 (`wideDesc`) spend whenever `wideDesc ≠ smallDesc`. -/
#tooth tooth_wide_desc_rejected_before_growth :
    ∀ {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg},
      EntryValid H Q P C mem args pre →
      (mem 16#64).1.toNat < 4 ^ initialDepth →
      recAt mem 30#64 ≠ recAt mem 14#64 →
      dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 ≠ recAt mem 30#64 := by
  intro _ _ _ _ _ _ _ hv hlt hne hwide
  rcases hv.childDescOk with hsm | ⟨_, hge⟩
  · exact hne (hwide.symm.trans hsm)
  · exact Nat.not_lt_of_le hge hlt

/-- An account whose terms name no depth-20 circuit (a zero descriptor in cell 30) is checked by the depth-12 circuit alone,
and its note tree ends below `4^12`: what its way out reads. -/
theorem entry_without_wide_stays_at_depth_12
    {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg}
    (hv : EntryValid H Q P C mem args pre) (h0 : recAt mem 30#64 = Dg.zero) :
    dgS (heapStream mem ((mem 9#64).1 + (mem ((mem 9#64).1 + 4#64)).2)) 0 = recAt mem 14#64 ∧
      (mem 16#64).1.toNat + 3 < 4 ^ initialDepth := by
  have hroom := hv.narrowRoom h0
  have h4 : 4 ≤ 4 ^ initialDepth := by unfold initialDepth; decide
  refine ⟨?_, by omega⟩
  rcases hv.childDescOk with hsm | ⟨_, hge⟩
  · exact hsm
  · exact absurd hge (by omega)

/-- With a zero `wideDesc`, `EntryValid` refuses a tree that three more notes would fill to `4^12`. -/
#tooth tooth_no_wide_refuses_growth :
    ∀ {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap} {args pre : Dg},
      EntryValid H Q P C mem args pre →
      recAt mem 30#64 = Dg.zero →
      (mem 16#64).1.toNat ≠ 4 ^ initialDepth - 3 := by
  intro _ _ _ _ _ _ _ hv h0 heq
  have := hv.narrowRoom h0
  have h4 : 4 ≤ 4 ^ initialDepth := by unfold initialDepth; decide
  omega

#assert_std_axioms book_ids installed terms_inj d50OfNat_d50Val d50Val_le_max400
  gapLeaf_of_d50 ltWordsSpec_iff ltNode_spec_iff keySpec_canonical
  path_up path_validator validator_of_path
  readNode_bwp ascendM_bwp sameNode_bwp path_region book_path
  ready_of_checked_growth Ready.bounds Ready.next_eq Ready.eq book_entry_accepted book_entry_spent_twice
  constDg_bwp eqDM'_bwp neZeroD_bwp constWordsM_bwp literalPart_bwp xorL_bwp take50_bwp
  packOnePartM_bwp packPartsLoop_bwp packParts_bwp framedLoop_bwp framed_bwp
  absorbBlockM_bwp absorbLoop_bwp absorbM_bwp rawM_bwp hash32FramedM_bwp
  chunksWordLoop_bwp chunksLoop_bwp chunksM_bwp quadBlkLoop_bwp quadNodeM_bwp
  ltLimbsM_bwp ltNode_bwp keyM_bwp emptyM_bwp growLookupM_bwp growM_bwp
  updateM_bwp insertM_bwp treeCommitM_bwp
  frontierRowReadM_bwp frontierRowsM_bwp frontierM_bwp viewM_bwp
  frontierPushLoop_bwp frontierPushM_bwp frontierRootLoop_bwp frontierRootM_bwp
  sameRowM_bwp sameGridM_bwp
  publish_bwp expected_length regionC_run accepted_region emptyTable_valid
  entry_frame transitionM_bwp entry_bwp book_entry_run book_entry_sound machine_entry_sound book_publishes
  book_entry_global_nullifiers_sound pool5_child_hiding_sound book_entry_hiding_child_sound
  credential_child_hiding_sound
  tooth_wrong_right_half tooth_full_at_max_depth tooth_stale_anchor
  tooth_frontier_without_carry_collides_with_empty tooth_wide_desc_rejected_before_growth
  entry_without_wide_stays_at_depth_12 tooth_no_wide_refuses_growth

end PanZk.Zkvm.SolanaSquared.Pool5Leg
