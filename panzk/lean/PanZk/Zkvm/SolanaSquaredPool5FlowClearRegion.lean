-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5LegLemmas
import PanZk.WitnessedCall.ValueCommitGadgets

/-!
# One order of the clearing leg

Check the Pool5 child, both occurrences of the order context, the public
withdrawal, expiry and the anchor. Extend the ordered digest with exactly
the escrow, ciphertext digest (including crowd) and fee commitment.
The caller supplies the account scope, venue, current anchor window,
descriptor and running digest. This region is not an entry point.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified)
open Dsig.Spine (BinPcsShape)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SolanaSquared.Pool5Leg

set_option autoImplicit false

def spendId : Nat := 9

def bindingM (sc venue : DW) (expiry : Wire) (ct : DW) : SemM DW :=
  hash32FramedM "solana-squared.flow-order/v2" [(32, sc.wires), (32, venue.wires), (8, [expiry]), (32, ct.wires)]

def binding (P : Permutation) (sc venue : Dg) (expiry : Word) (ct : Dg) : Dg :=
  hash32FramedSpec P "solana-squared.flow-order/v2" [(32, sc.words), (32, venue.words), (8, [expiry]), (32, ct.words)]

def spendProg : SemM Wire := do
  let base : Wire := ⟨2⟩
  let expiry : Wire := ⟨3⟩
  let slot : Wire := ⟨4⟩
  let idx : Wire := ⟨5⟩
  let count : Wire := ⟨6⟩
  let anchors : Wire := ⟨7⟩
  let sc := dwAt 8
  let venue := dwAt 12
  let ct := dwAt 16
  let desc := dwAt 20
  let prev := dwAt 24
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireLtW zero base
  requireLeW slot expiry
  requireLtW idx count
  requireLeW count (← k 256)
  neZeroD desc z
  let ctx ← bindingM sc venue expiry ct
  let out ← childM base
  sameD desc (← fourM (fun i => wordM out (0 + i)) 0)
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD anchor (← readD (← anchors +w (← shlW idx 1)))
  sameD sc (← fourM (fun i => wordM out (nameWords + i)) 4)
  let escrow ← fourM (fun i => wordM out (nameWords + i)) 16
  let fee ← fourM (fun i => wordM out (nameWords + i)) 24
  neZeroD escrow z
  sameD z (← fourM (fun i => wordM out (nameWords + i)) 28)
  requireEqW zero (← wordM out (nameWords + 32))
  sameD ctx (← fourM (fun i => wordM out (nameWords + i)) 33)
  sameD ctx (← fourM (fun i => wordM out (nameWords + i)) 37)
  let next ← chainM prev [escrow, ct, fee]
  return (← allocD next).fromHashPtr

def window (mem : Heap) (base : Word) := heapStream mem (base + (mem (base + 4#64)).2)

structure SpendChecked (H : Comp) (Q : Asked) (P : Permutation) (C : SRec → Prop) (mem : Heap)
    (base expiry slot idx count anchors : Word) (sc venue ct desc prev : Dg) (ret : Word) : Prop where
  start : 0 < base.toNat
  valid : slot.toNat ≤ expiry.toNat
  inRange : idx.toNat < count.toNat ∧ count.toNat ≤ 256
  even : base.getLsbD 0 = false
  low : base.toNat < 2 ^ 32
  call : ∃ f f', C ⟨0#64, 0#64, base, f, (mem (base + 4#64)).2, f', 0#64, []⟩
  descriptor : dgS (window mem base) 0 = desc ∧ desc ≠ Dg.zero
  anchored : dgS (window mem base) (nameWords + 0) = recAt mem (anchors + (idx <<< 1))
  scope : dgS (window mem base) (nameWords + 4) = sc
  present : dgS (window mem base) (nameWords + 16) ≠ Dg.zero
  asset : dgS (window mem base) (nameWords + 28) = Dg.zero
  withdrawal : window mem base (nameWords + 32) = 0#64
  bound : dgS (window mem base) (nameWords + 33) = binding P sc venue expiry ct
  context : dgS (window mem base) (nameWords + 37) = binding P sc venue expiry ct
  digest : recAt mem ret = chainFrom H prev [dgS (window mem base) (nameWords + 16), ct, dgS (window mem base) (nameWords + 24)]
  queried : ChainIn H Q prev [dgS (window mem base) (nameWords + 16), ct, dgS (window mem base) (nameWords + 24)]

variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {H : Comp} {Q : Asked}
  {P : Permutation} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem bindingM_bwp (hp : IsPerm P sponge) {sc venue ct : DW} {expiry : Wire}
    (hsc : sc.Lt n) (hv : venue.Lt n) (he : expiry.id < n) (hc : ct.Lt n) :
    SemBWP mem sponge C V g true n es (bindingM sc venue expiry ct)
      (fun o m _ => n ≤ m ∧ o.Lt m ∧ o.v V = binding P (sc.v V) (venue.v V) (V expiry.id) (ct.v V)) := by
  unfold bindingM
  refine (hash32FramedM_bwp hp _ (parts := [(32, sc.wires), (32, venue.wires), (8, [expiry]), (32, ct.wires)]) ?_).weaken ?_
  · obtain ⟨_, _, _, _⟩ := hsc
    obtain ⟨_, _, _, _⟩ := hv
    obtain ⟨_, _, _, _⟩ := hc
    intro p hx x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at h
    all_goals first | subst h; assumption | rcases h with rfl | rfl | rfl | rfl <;> omega
  intro _ _ _ _ h
  exact h

set_option maxHeartbeats 4000000 in
theorem spendProg_bwp (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (hn : 28 ≤ n) :
    SemBWP mem sponge C V g true n es spendProg (fun ret _ _ =>
      SpendChecked H Q P C mem (V 2) (V 3) (V 4) (V 5) (V 6) (V 7)
        ((dwAt 8).v V) ((dwAt 12).v V) ((dwAt 16).v V) ((dwAt 20).v V) ((dwAt 24).v V) (V ret.id)) := by
  have a : (dwAt 8).Lt n := by unfold dwAt; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  have b : (dwAt 12).Lt n := by unfold dwAt; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  have c : (dwAt 16).Lt n := by unfold dwAt; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  have d : (dwAt 20).Lt n := by unfold dwAt; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  have e : (dwAt 24).Lt n := by unfold dwAt; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  unfold spendProg k
  dsimp only
  bstep zero hz
  have zz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp [DW.v, hz, Dg.zero]
  bstep nz pos
  refine (SemBWP.of_semWP (wp_requireLeW (by dsimp; omega) (by dsimp; omega))).step ?_
  intro _ _ _ _ ⟨_, _, valid⟩
  bstep inside hi
  bstep cap hcap
  refine (SemBWP.of_semWP (wp_requireLeW (by dsimp; omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, count⟩
  refine (neZeroD_bwp (d.mono (by omega)) (by dlt) zz).step ?_
  intro _ _ _ _ ⟨_, nd⟩
  bfrag bindingM_bwp hp (a.mono (by omega)) (b.mono (by omega)) (by dsimp; omega) (c.mono (by omega)) with ctx hctx
  refine (childM_bwp (by dsimp; omega)).step ?_
  intro out _ _ _ ⟨_, _, even, low, call, hptr⟩
  bfrag fourM_bwp (by omega) 0 0 with desc hd
  refine (sameD_bwp (d.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, ds⟩
  bfrag fourM_bwp (by omega) nameWords 0 with anchor ha
  bstep off hoff
  bstep ptr haddr
  bfrag readD_bwp (by omega) with row hrow
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, rowEq⟩
  bfrag fourM_bwp (by omega) nameWords 4 with scope hscope
  refine (sameD_bwp (a.mono (by omega)) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, scopeEq⟩
  bfrag fourM_bwp (by omega) nameWords 16 with escrow he
  bfrag fourM_bwp (by omega) nameWords 24 with fee hf
  refine (neZeroD_bwp (by dlt) (by dlt) zz).step ?_
  intro _ _ _ _ ⟨_, present⟩
  bfrag fourM_bwp (by omega) nameWords 28 with asset has
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, assetEq⟩
  bfrag wordM_bwp (by omega) (nameWords + 32) with amt hamt
  bstep paid hpaid
  bfrag fourM_bwp (by omega) nameWords 33 with bind hbind
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, bindEq⟩
  bfrag fourM_bwp (by omega) nameWords 37 with extra hextra
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_, extraEq⟩
  bfrag chainM_bwp hs _ (e.mono (by omega)) (by dall) with next hnxt
  bfrag allocD_bwp (by dlt) with ret hret
  refine .pure fun _ _ _ => ?_
  have ptrEq : heapStream mem (V out.id) = window mem (V 2) := by rw [hptr]; rfl
  rw [ptrEq] at hd ha hscope he hf has hamt hbind hextra
  simp only [List.map_cons, List.map_nil, he, hf] at hnxt
  exact {
    start := by simpa only [hz, BitVec.toNat_zero] using pos
    valid := valid rfl
    inRange := ⟨hi, by simpa [hcap] using count rfl⟩
    even := even
    low := low
    call := call
    descriptor := ⟨hd.symm.trans (ds rfl).symm, nd⟩
    anchored := by rw [← ha, rowEq rfl, hrow, haddr, hoff]; rfl
    scope := hscope.symm.trans (scopeEq rfl).symm
    present := he ▸ present
    asset := has.symm.trans ((assetEq rfl).symm.trans zz)
    withdrawal := hamt.symm.trans (hpaid.symm.trans hz)
    bound := hbind.symm.trans ((bindEq rfl).symm.trans hctx)
    context := hextra.symm.trans ((extraEq rfl).symm.trans hctx)
    digest := hret.trans hnxt.1
    queried := hnxt.2 }

def spendRegion := SemM.regionC spendId "flow_clear_spend" 1 26 spendProg

theorem spend_region {B : SemBook} {r : SRec} (inst : TransparentMachine.Installed B spendId spendRegion)
    (hs : IsComp H Q sponge) (hp : IsPerm P sponge) (run : BookSem B mem sponge r)
    (id : r.region = BitVec.ofNat 64 spendId) (ok : r.status = 0#64) :
    SpendChecked H Q P (BookSem B mem sponge) mem (r.carry.getD 0 0#64) (r.carry.getD 1 0#64)
      (r.carry.getD 2 0#64) (r.carry.getD 3 0#64) (r.carry.getD 4 0#64) (r.carry.getD 5 0#64)
      (dgAt r.carry 6) (dgAt r.carry 10) (dgAt r.carry 14) (dgAt r.carry 18) (dgAt r.carry 22) r.ret := by
  refine accepted_region (prog := spendProg) (ncarry := 26) (cost := 1) (name := "flow_clear_spend")
    (Post := SpendChecked H Q P (BookSem B mem sponge) mem (r.carry.getD 0 0#64) (r.carry.getD 1 0#64)
      (r.carry.getD 2 0#64) (r.carry.getD 3 0#64) (r.carry.getD 4 0#64) (r.carry.getD 5 0#64)
      (dgAt r.carry 6) (dgAt r.carry 10) (dgAt r.carry 14) (dgAt r.carry 18) (dgAt r.carry 22))
    inst run id ok fun V es h => ?_
  have eq (i : Nat) (lo : i + 3 < 26) : dgAt r.carry i = (dwAt (2+i)).v V := by
    simp only [dgAt, dwAt, DW.v, Nat.add_assoc]
    rw [h i (by omega), h (i+1) (by omega), h (i+2) (by omega), h (i+3) lo]
  rw [eq 6 (by decide), eq 10 (by decide), eq 14 (by decide), eq 18 (by decide), eq 22 (by decide),
    ← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), ← h 4 (by decide), ← h 5 (by decide)]
  exact spendProg_bwp hs hp (by decide)

/-- A verifier and a spend region. Deliberately has no state ABI. -/
def spendBook : SemBook where
  name := "flow_clear_order"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := machineBook.srcs ++ [spendRegion]

theorem spend_ids : spendBook.srcs.map (·.regionId) = List.range 10 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots spendId "flow_clear_spend" 1 26 spendProg
  simp only [List.map_cons, List.map_nil, spendRegion, e]
  rfl

theorem spend_installed : IsMachine spendBook := by
  have h := has_of spendBook 10 (by decide) spend_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

/-- From an accepted record in the concrete book, recover the actual
hiding verifier result, or a collision of these two descriptor names. -/
theorem spend_verified {r : SRec} {dom : UInt8} {D : List Word} {c : TransparentHiding.Circuit}
    {p : BinPcsShape} {child : Child}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (run : BookSem spendBook mem (realSponge 12 dom) r)
    (id : r.region = BitVec.ofNat 64 spendId) (ok : r.status = 0#64)
    (pin : dgAt r.carry 18 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    let base := r.carry.getD 0 0#64
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧ HidingVerified c p
        ((List.range child.stated.length).map fun j => (window mem base (nameWords + j)).toNat) S := by
  intro base
  have h := spend_region (has_of spendBook 10 (by decide) spend_ids spendId spendRegion rfl) hs hp run id ok
  rcases called_proof spend_installed h.even h.low h.call (h.descriptor.1.trans pin) child hD with bad | ⟨S, proof, words⟩
  · exact .inl bad
  have e : ((List.range child.stated.length).map fun j => (window mem base (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have lt : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    exact congrArg BitVec.toNat (words i _ (List.getElem?_eq_getElem lt))
  exact .inr ⟨S, proof, e ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S proof⟩

#assert_std_axioms bindingM_bwp spendProg_bwp spend_region spend_verified

/-! Region controls. Only the child call is stubbed. Run the actual region
operations with a heap containing its returned words and real permutations.
These test the parent guards, not the validity of a child proof. -/
namespace RegionControls

private def perm12 (a : List Word) : List Word :=
  let k := Dsig.Emit.keccakP12 (PanZk.WitnessedCall.Text.ksOf a)
  (List.range 25).map (PanZk.WitnessedCall.Text.lanesOf k)

private def answer (statement : List Word) : Query → Reply
  | .read p =>
    if p = 24 then [0, 200]
    else if p = 8 then [6, 0]
    else if p = 9 then [0, 0]
    else [(statement.getD (2 * (p.toNat - 220)) 0), (statement.getD (2 * (p.toNat - 220) + 1) 0)]
  | .hash ws 25 => perm12 ws
  | .hash ws 4 => (perm12 ((List.range 25).map (sponge64InitState 31 (fun j => ws.getD j 0)))).take 4
  | .alloc _ => [400]
  | .call .. => [200, 1, 0]
  | _ => []

private def simulate (slot ct withdraw : Word) (badContext : Bool) : Bool :=
  let sc : Dg := ⟨1, 0, 0, 0⟩
  let venue : Dg := ⟨2, 0, 0, 0⟩
  let ctx := (binding perm12 sc venue 9 ⟨3, 0, 0, 0⟩).words
  let input := [20, 9, slot, 0, 1, 8] ++ sc.words ++ venue.words ++ [ct, 0, 0, 0, 4, 0, 0, 0] ++ Dg.zero.words
  let statement := [4,0,0,0, 6,0,0,0] ++ sc.words ++ [7,0,0,0, 8,0,0,0, 9,0,0,0, 10,0,0,0, 11,0,0,0] ++
    Dg.zero.words ++ [withdraw] ++ ctx ++ (if badContext then Dg.zero.words else ctx)
  let init := einit spendRegion 0 0 10 input []
  let endState := spendRegion.ops.foldl (fun es op =>
    let test := estep { es with log := [] } op
    let replies := test.log.map fun q => answer statement q.1
    estep { es with rs := replies } op) init
  let out := evalSrc spendRegion 0 0 10 input (endState.log.map Prod.snd)
  out.status == 0 && out.ret == 400

#guard simulate 9 3 0 false
#guard !(simulate 10 3 0 false)
#guard !(simulate 9 5 0 false)
#guard !(simulate 9 3 1 false)
#guard !(simulate 9 3 0 true)

end RegionControls

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
