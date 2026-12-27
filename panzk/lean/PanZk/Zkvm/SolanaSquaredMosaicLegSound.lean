-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredMosaicLeg
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount
import PanZk.Zkvm.ProofFission.Lane
import PanZk.Zkvm.SemBookLookFree
import Dsig.Tactics.StdAxioms

/-!
# Soundness of emitted Surface Mosaic closing-book children

For any lookup-free `SlabCircuit` `c` and state size `states`, proves that an accepted
state-entry run of `mosaicBook c states asset` establishes:
- `mosaicBook_anchors_ok`: the book passes `checkBookAnchors` for every `c`, `states`, `asset`
  (look-free single-region book with certified field-free `SemM` operations);
- `mosaicBook_sound` (`asset = none`, `StateAbi ⟨4, 3⟩`): the circuit has a witness satisfying
  `checkBaseSat c (args ++ pre ++ post) w = true`, the public args equal `mosaicTerms c`, the
  pre/post commitments are `mosaicStateRoot H pre` and `mosaicStateRoot H post`, and all three
  outputs are `0#64`;
- `mosaicPortBook_sound` (`asset = some a`, `StateAbi ⟨4, 17⟩`): the circuit has a witness
  satisfying `checkBaseSat c ((args ++ ctx) ++ pre ++ post) w = true` where `ctx` is
  `tx[4] ++ [nonce, slot] ++ key[4] ++ inst[4] ++ [cash, amount]`, both gains satisfy `Small`,
  `a = 0 → amount = 0#64`, the public args equal `mosaicTerms c`, pre/post commitments are
  `mosaicStateRoot H pre` and `mosaicStateRoot H post`, and all 17 outputs match
  `[0, cash, amount, tx0..3, nonce, slot, key0..3, inst0..3]`;
- `mosaicPaymentBook_sound` (`asset = some a`, `payment = true`): additionally proves the
  transaction opens to the signed payment salt (`PaymentOpening`).
-/

namespace PanZk.Zkvm.SolanaSquared.MosaicLeg

open Dsig.Compiler SlabCircuit
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemBookLookFree
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (wp_mulW low high)

set_option autoImplicit false

/-! ## 1. Look-free anchor proof for arbitrary `mosaicBook c states asset` -/

private def NoLookSP {α : Type} (m : CertSP α) : Prop :=
  ∀ n nx, ∀ op ∈ (m.act.run ⟨n, nx, []⟩).2.ops, sopNoLook op = true

private def NoLookM {α : Type} (m : SemM α) : Prop :=
  ∀ g, NoLookSP (m g)

private theorem noLookSP_pure {α : Type} (a : α) : NoLookSP (CertSP.pure a) := by
  intro n nx op hop
  simp [CertSP.pure, Pure.pure, StateT.pure, StateT.run] at hop

private theorem noLookSP_bind {α β : Type} {m : CertSP α} {k : α → CertSP β}
    (hm : NoLookSP m) (hk : ∀ a, NoLookSP (k a)) : NoLookSP (CertSP.bind m k) := by
  intro n nx op hop
  let r1 := m.act.run ⟨n, nx, []⟩
  have hm0 := m.wf n nx []
  dsimp only at hm0
  have hst : r1.2 = ⟨r1.2.nvals, nx, r1.2.ops⟩ := by
    cases h : r1.2
    have hnx : r1.2.nexts = nx := hm0.2.2.1
    rw [h] at hnx; dsimp only at hnx; subst hnx; rfl
  have hrun : (CertSP.bind m k).act.run ⟨n, nx, []⟩ = (k r1.1).act.run ⟨r1.2.nvals, nx, r1.2.ops⟩ := by
    show (k r1.1).act.run r1.2 = _
    rw [hst]
  rw [hrun] at hop
  have hk0 := (k r1.1).wf r1.2.nvals nx r1.2.ops
  dsimp only at hk0
  rw [hk0.2.2.2.1] at hop
  rcases List.mem_append.1 hop with h | h
  · exact hk r1.1 r1.2.nvals nx op h
  · exact hm n nx op h

private theorem noLookSP_emitOp (op : SOp) (h : op.noField = true) (hl : sopNoLook op = true) :
    NoLookSP (CertSP.emitOp op h) := by
  intro n nx u hu
  have hu' : u ∈ [op] := hu
  exact (List.mem_singleton.1 hu') ▸ hl

private theorem noLookM_pure {α : Type} (a : α) : NoLookM (Pure.pure a : SemM α) :=
  fun _ => noLookSP_pure a

private theorem noLookM_bind {α β : Type} {m : SemM α} {k : α → SemM β}
    (hm : NoLookM m) (hk : ∀ a, NoLookM (k a)) : NoLookM (m >>= k) :=
  fun g => noLookSP_bind (hm g) (fun a => hk a g)

private theorem noLookM_emitW (α : SemTy) (op : SOp) (h : op.noField = true)
    (hl : sopNoLook op = true) : NoLookM (emitW α op h) :=
  fun _ => noLookSP_bind (noLookSP_emitOp op h hl) (fun _ => noLookSP_pure _)

private theorem constW_noLook (c : BitVec 64) : NoLookM (constW c) := noLookM_emitW _ _ rfl rfl
private theorem xorW_noLook {α : SemTy} (a b : W α) : NoLookM (xorW a b) := noLookM_emitW _ _ rfl rfl
private theorem andW_noLook {α : SemTy} (a b : W α) : NoLookM (andW a b) := noLookM_emitW _ _ rfl rfl
private theorem orW_noLook {α : SemTy} (a b : W α) : NoLookM (orW a b) := noLookM_emitW _ _ rfl rfl
private theorem notW_noLook {α : SemTy} (a : W α) : NoLookM (notW a) := noLookM_emitW _ _ rfl rfl
private theorem addW_noLook (a b : W .u64) : NoLookM (addW a b) := noLookM_emitW _ _ rfl rfl
private theorem isZeroW_noLook {α : SemTy} (a : W α) : NoLookM (isZeroW a) := noLookM_emitW _ _ rfl rfl
private theorem ltW_noLook {α : SemTy} (a b : W α) : NoLookM (ltW a b) := noLookM_emitW _ _ rfl rfl
private theorem eqW_noLook {α : SemTy} (a b : W α) : NoLookM (eqW a b) :=
  noLookM_bind (xorW_noLook a b) fun _ => isZeroW_noLook _
private theorem muxW_noLook {α : SemTy} (c : W .mask) (t f : W α) : NoLookM (muxW c t f) :=
  noLookM_emitW _ _ rfl rfl

private theorem trapWhenW_noLook (bad : W .mask) : NoLookM (trapWhenW bad) := fun _ =>
  noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ =>
    noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ => noLookSP_pure ()

private theorem requireW_noLook (ok : W .mask) : NoLookM (requireW ok) :=
  noLookM_bind (notW_noLook ok) fun _ => trapWhenW_noLook _

private theorem requireEqW_noLook {α : SemTy} (a b : W α) : NoLookM (requireEqW a b) :=
  noLookM_bind (noLookM_bind (xorW_noLook a b) fun _ => isZeroW_noLook _) fun _ => requireW_noLook _

private theorem requireLtW_noLook {α : SemTy} (a b : W α) : NoLookM (requireLtW a b) :=
  noLookM_bind (ltW_noLook a b) fun _ => requireW_noLook _

private theorem consReadW_noLook (p : W .consPtr) : NoLookM (consReadW p) := fun _ =>
  noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ => noLookSP_pure _

private theorem consAllocW_noLook (f s : W .u64) : NoLookM (consAllocW f s) := fun _ =>
  noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ => noLookSP_pure _

private theorem hash8W_noLook (w0 w1 w2 w3 w4 w5 w6 w7 : W .u64) :
    NoLookM (hash8W w0 w1 w2 w3 w4 w5 w6 w7) := fun _ =>
  noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ => noLookSP_pure _

private theorem hashAllocW_noLook (v0 v1 v2 v3 : W .u64) : NoLookM (hashAllocW v0 v1 v2 v3) := fun _ =>
  noLookSP_bind (noLookSP_emitOp _ rfl rfl) fun _ => noLookSP_pure _

private theorem hashD_noLook (x y : DW) : NoLookM (hashD x y) :=
  noLookM_bind (hash8W_noLook x.a x.b x.c x.d y.a y.b y.c y.d) fun _ => noLookM_pure _

private theorem allocD_noLook (x : DW) : NoLookM (allocD x) := hashAllocW_noLook x.a x.b x.c x.d

private theorem sameD_noLook (x y : DW) : NoLookM (sameD x y) :=
  noLookM_bind (xorW_noLook x.a y.a) fun _ =>
  noLookM_bind (xorW_noLook x.b y.b) fun _ =>
  noLookM_bind (xorW_noLook x.c y.c) fun _ =>
  noLookM_bind (xorW_noLook x.d y.d) fun _ =>
  noLookM_bind (orW_noLook _ _) fun _ =>
  noLookM_bind (orW_noLook _ _) fun _ =>
  noLookM_bind (orW_noLook _ _) fun _ =>
  noLookM_bind (constW_noLook 0#64) fun _ => requireEqW_noLook _ _

private theorem smallM_noLook (x : W .u64) : NoLookM (smallM x) :=
  noLookM_bind (constW_noLook _) fun _ =>
  noLookM_bind (addW_noLook _ _) fun _ =>
  noLookM_bind (constW_noLook _) fun _ => requireLtW_noLook _ _

private theorem eqDM_noLook (x y : DW) : NoLookM (eqDM x y) :=
  noLookM_bind (eqW_noLook x.a y.a) fun _ =>
  noLookM_bind (eqW_noLook x.b y.b) fun _ =>
  noLookM_bind (eqW_noLook x.c y.c) fun _ =>
  noLookM_bind (eqW_noLook x.d y.d) fun _ =>
  noLookM_bind (andW_noLook _ _) fun _ =>
  noLookM_bind (andW_noLook _ _) fun _ => andW_noLook _ _

private theorem muxD_noLook (c : W .mask) (x y : DW) : NoLookM (muxD c x y) :=
  noLookM_bind (muxW_noLook c x.a y.a) fun _ =>
  noLookM_bind (muxW_noLook c x.b y.b) fun _ =>
  noLookM_bind (muxW_noLook c x.c y.c) fun _ =>
  noLookM_bind (muxW_noLook c x.d y.d) fun _ => noLookM_pure _

private theorem chainM_noLook : ∀ (x : DW) (l : List DW), NoLookM (chainM x l)
  | x, [] => noLookM_pure x
  | x, y :: l => noLookM_bind (hashD_noLook x y) fun h => chainM_noLook h l

private theorem checkPayment_noLook (n : Nat) (pub : Nat → Wire) (asset : UInt64) (post : DW)
    (zero : Wire) : NoLookM (checkPayment n pub asset post zero) := by
  unfold checkPayment
  have hpair : ∀ i : Nat, NoLookM (do
      let p ← constW (BitVec.ofNat 64 (2 * ((n + 3) / 4) + i))
      consReadW p.toConsPtr) := fun _ =>
    noLookM_bind (constW_noLook _) fun _ => consReadW_noLook _
  refine noLookM_bind (hpair 0) fun _ =>
    noLookM_bind (hpair 1) fun _ =>
    noLookM_bind (hpair 2) fun _ =>
    noLookM_bind (hpair 3) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (chainM_noLook _ _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (chainM_noLook _ _) fun _ =>
    noLookM_bind (hashD_noLook _ _) fun _ =>
    noLookM_bind (chainM_noLook _ _) fun _ =>
    noLookM_bind (hashD_noLook _ _) fun _ =>
    noLookM_bind (eqDM_noLook _ _) fun _ =>
    noLookM_bind (muxD_noLook _ _ _) fun _ => sameD_noLook _ _

private theorem mulW_noLook (a b : W .u64) : NoLookM (ProofFission.Book.mulW a b) :=
  noLookM_bind (noLookM_emitW _ _ rfl rfl) fun _ => noLookM_pure _

private theorem shiftTerm_noLook (x : Wire) (op : SlabShiftOp) : NoLookM (shiftTerm x op) := by
  cases op with
  | id => exact noLookM_pure x
  | rsm rot ash m =>
    dsimp only [shiftTerm]
    split
    · refine noLookM_bind (noLookM_pure x) fun r => ?_
      split
      · exact noLookM_bind (noLookM_pure r) fun s =>
          noLookM_bind (constW_noLook m.bits) fun c => andW_noLook s c
      · exact noLookM_bind (noLookM_emitW _ _ rfl rfl) fun s =>
          noLookM_bind (constW_noLook m.bits) fun c => andW_noLook s c
    · refine noLookM_bind (noLookM_emitW _ _ rfl rfl) fun r => ?_
      split
      · exact noLookM_bind (noLookM_pure r) fun s =>
          noLookM_bind (constW_noLook m.bits) fun c => andW_noLook s c
      · exact noLookM_bind (noLookM_emitW _ _ rfl rfl) fun s =>
          noLookM_bind (constW_noLook m.bits) fun c => andW_noLook s c
  | sll _ | srl _ | sar _ | rotr32 _ | rotr64 _ | sll32 _ | srl32 _ =>
    exact noLookM_emitW _ _ rfl rfl

private theorem linearGo_noLook (w : Nat → Wire) : ∀ (acc : Wire) (ts : List (Nat × SlabShiftOp)),
    NoLookM (linearGo w acc ts)
  | acc, [] => noLookM_pure acc
  | acc, (i, op) :: rest =>
    noLookM_bind (shiftTerm_noLook (w i) op) fun v =>
      noLookM_bind (xorW_noLook acc v) fun a => linearGo_noLook w a rest

private theorem linear_noLook (w : Nat → Wire) (l : SlabLin) : NoLookM (linear w l) :=
  noLookM_bind (constW_noLook l.constWord) fun a => linearGo_noLook w a l.terms

private theorem checkAndRows_noLook (w : Nat → Wire) : ∀ (rs : List SlabAndRow),
    NoLookM (checkAndRows w rs)
  | [] => noLookM_pure ()
  | r :: rs =>
    noLookM_bind (linear_noLook w r.a) fun a =>
    noLookM_bind (linear_noLook w r.b) fun b =>
    noLookM_bind (andW_noLook a b) fun ab =>
    noLookM_bind (linear_noLook w r.c) fun c =>
    noLookM_bind (requireEqW_noLook ab c) fun _ => checkAndRows_noLook w rs

private theorem checkMulRows_noLook (w : Nat → Wire) : ∀ (rs : List SlabMul64Row),
    NoLookM (checkMulRows w rs)
  | [] => noLookM_pure ()
  | r :: rs =>
    noLookM_bind (linear_noLook w r.lhs) fun lhs =>
    noLookM_bind (linear_noLook w r.rhs) fun rhs =>
    noLookM_bind (mulW_noLook lhs rhs) fun p =>
    noLookM_bind (linear_noLook w r.lo) fun lo =>
    noLookM_bind (requireEqW_noLook p.1 lo) fun _ =>
    noLookM_bind (linear_noLook w r.hi) fun hi =>
    noLookM_bind (requireEqW_noLook p.2 hi) fun _ => checkMulRows_noLook w rs

private theorem checkRows_noLook (c : SlabCircuit) (w : Nat → Wire) : NoLookM (checkRows c w) :=
  noLookM_bind (checkAndRows_noLook w c.allAndRows) fun _ => checkMulRows_noLook w c.mulRows

private theorem commitGo_noLook (w : Nat → Wire) : ∀ (d : DW) (is : List Nat),
    NoLookM (commitGo w d is)
  | d, [] => noLookM_pure d
  | d, _ :: is =>
    noLookM_bind (hashD_noLook d _) fun d' => commitGo_noLook w d' is

private theorem commit_noLook (words : List Wire) (zero : Wire) : NoLookM (commit words zero) :=
  noLookM_bind (constW_noLook _) fun _ => commitGo_noLook _ _ _

private theorem packOutsGo_noLook : ∀ (tail : Wire) (xs : List Wire), NoLookM (packOutsGo tail xs)
  | tail, [] => noLookM_pure tail
  | tail, x :: xs =>
    noLookM_bind (consAllocW_noLook x tail) fun (c : W .consPtr) =>
      packOutsGo_noLook c.fromConsPtr xs

private theorem packOuts_noLook (post : DW) (outs : List Wire) (zero : Wire) :
    NoLookM (packOuts post outs zero) :=
  noLookM_bind (allocD_noLook post) fun (root : W .hashPtr) =>
  noLookM_bind (packOutsGo_noLook zero outs.reverse) fun (tail : Wire) =>
  noLookM_bind (consAllocW_noLook root.fromHashPtr tail) fun (ret : W .consPtr) =>
  noLookM_pure ret.fromConsPtr

private theorem readWordsGo_noLook : ∀ (acc : Array Wire) (is : List Nat),
    NoLookM (readWordsGo acc is)
  | acc, [] => noLookM_pure acc
  | acc, _ :: is =>
    noLookM_bind (constW_noLook _) fun (p : Wire) =>
    noLookM_bind (consReadW_noLook p.toConsPtr) fun (r : Wire × Wire) =>
    readWordsGo_noLook ((acc.push r.1).push r.2) is

private theorem entry_noLook (c : SlabCircuit) (states : Nat) (asset : Option UInt64)
    (payment : Bool := false) : NoLookM (entry c states asset payment) := by
  unfold entry
  refine noLookM_bind (constW_noLook _) fun zero =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (constW_noLook _) fun _ =>
    noLookM_bind (sameD_noLook _ _) fun _ =>
    noLookM_bind (readWordsGo_noLook _ _) fun _ =>
    noLookM_bind (checkRows_noLook c _) fun _ =>
    noLookM_bind (commit_noLook _ zero) fun pre =>
    noLookM_bind (sameD_noLook _ pre) fun _ =>
    noLookM_bind (commit_noLook _ zero) fun post => ?_
  cases asset with
  | none => exact packOuts_noLook post _ zero
  | some a =>
    refine noLookM_bind (smallM_noLook _) fun _ =>
      noLookM_bind (smallM_noLook _) fun _ => ?_
    dsimp only
    split
    · refine noLookM_bind (requireEqW_noLook _ _) fun _ => ?_
      cases payment with
      | false => exact packOuts_noLook post _ zero
      | true => exact noLookM_bind (checkPayment_noLook _ _ a post zero) fun _ => packOuts_noLook post _ zero
    · cases payment with
      | false => exact packOuts_noLook post _ zero
      | true => exact noLookM_bind (checkPayment_noLook _ _ a post zero) fun _ => packOuts_noLook post _ zero

/-- Every emitted `mosaicBook c states asset payment` passes `checkBookAnchors` unconditionally. -/
theorem mosaicBook_anchors_ok (c : SlabCircuit) (states : Nat) (asset : Option UInt64)
    (payment : Bool := false) :
    checkBookAnchors (mosaicBook c states asset payment) 0 = true := by
  have hreg := semRegionC_no_slots 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)
  obtain ⟨hsrc, hnof, _, _⟩ := hreg
  have hnl : ∀ op ∈ (SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)).ops,
      sopNoLook op = true := by
    rw [hsrc]
    intro op hop
    dsimp only [SemM.toSP] at hop
    have hwf := (entry c states asset payment ⟨10⟩).wf 11 0 [.const (BitVec.allOnes 64)]
    dsimp only at hwf
    have hrun : (((entry c states asset payment ⟨10⟩).act.run ⟨10 + 1, 0, [.const (BitVec.allOnes 64)]⟩).2.ops) =
        ((entry c states asset payment ⟨10⟩).act.run ⟨11, 0, []⟩).2.ops ++ [.const (BitVec.allOnes 64)] := hwf.2.2.2.1
    rw [List.mem_reverse] at hop
    change op ∈ ((entry c states asset payment ⟨10⟩).act.run ⟨2 + 8 + 1, 0, [.const (BitVec.allOnes 64)]⟩).2.ops at hop
    rw [show (2 + 8 + 1 : Nat) = 10 + 1 from rfl, hrun, List.mem_append, List.mem_singleton] at hop
    rcases hop with h | rfl
    · exact entry_noLook c states asset payment ⟨10⟩ 11 0 op h
    · rfl
  apply checkBookAnchors_of_noLook
  · simp only [mosaicBook, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.2 hnl
  · have hrId : (SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)).regionId = 0 := by rw [hsrc]
    have hcost : (SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)).cost = 1 := by rw [hsrc]
    have hnf : (SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)).ops.all SOp.noField = true := by
      rw [hsrc]; exact List.all_eq_true.2 hnof
    simp only [mosaicBook, checkBookCosts, checkUniqueRegionIds, nodupNat,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil,
      hrId, hcost, hnf]
    decide

/-! ## 2. `SemBWP` proofs for every subprogram of `MosaicLeg.entry` -/

private theorem wp_emitShift {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} (op : WordCompile.ShiftOp) (ha : a.id < n) :
    SemWP V g gVal n es (emitW .u64 (.shift a.id op)) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = op.eval (V a.id)) := ⟨by
  intro hlen _ _ hAg _
  let es' := estep es (.shift a.id op)
  change Agree V es' at hAg
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.shift a.id op) rfl).2
  have hva : es.v a.id = V a.id := ((Agree.of_extends hext hAg) a.id (by rw [hlen]; exact ha)).symm
  have hlen' : es'.vals.length = n + 1 := by
    rw [(estep_vals_len_and_extends es (.shift a.id op) rfl).1, hlen]; rfl
  have hv : V n = op.eval (V a.id) := by
    rw [hAg n (by omega)]
    simp only [es', estep, ESt.push, ESt.pushAll]
    rw [hva]
    simp only [ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]
    rfl
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

private theorem shiftTerm_rsm_and {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n n' : Nat} {es : ESt}
    {s : Wire} {x : Word} (rot ash : Fin 64) (m : MaskCode)
    (hn : n ≤ n') (hsid : s.id < n')
    (hsv : V s.id = (WordCompile.ShiftOp.sar (UInt8.ofNat ash.val)).eval
      ((WordCompile.ShiftOp.rotr64 (UInt8.ofNat rot.val)).eval x)) :
    SemBWP mem sponge CallOk V g true n' es
      (do let c ← constW m.bits; andW s c)
      (fun o n₂ _ => n ≤ n₂ ∧ o.id < n₂ ∧ V o.id = (SlabShiftOp.rsm rot ash m).eval x) := by
  refine (SemBWP.of_semWP (wp_constW m.bits)).step ?_
  intro c n₃ _ l₃ ⟨hn₃, hcid, _, hcv⟩
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le hsid l₃) hcid)).weaken ?_
  intro o n₄ _ _ ⟨hn₄, hoid, _, hov⟩
  refine ⟨by omega, hoid, ?_⟩
  rw [hov, hsv, hcv, expanded_rsm]

private theorem shiftTerm_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {x : Wire} (hx : x.id < n) (op : SlabShiftOp) :
    SemBWP mem sponge CallOk V g true n es (shiftTerm x op) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ V o.id = op.eval (V x.id)) := by
  cases op with
  | id => exact .pure fun _ _ _ => ⟨Nat.le_refl _, hx, rfl⟩
  | rsm rot ash m =>
    have hrot0 : rot.val = 0 →
        (WordCompile.ShiftOp.rotr64 (UInt8.ofNat rot.val)).eval (V x.id) = V x.id := fun h => by
      simp only [WordCompile.ShiftOp.eval, UInt8.toNat_ofNat', h, Nat.zero_mod]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [hk]
    have hash0 : ∀ y : Word, ash.val = 0 →
        (WordCompile.ShiftOp.sar (UInt8.ofNat ash.val)).eval y = y := fun y h => by
      simp [WordCompile.ShiftOp.eval, h, BitVec.sshiftRight_zero]
    dsimp only [shiftTerm]
    by_cases h0 : rot.val = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      refine (SemBWP.pure (a := x) (Post := fun y n' _ => x = y ∧ n = n') (fun _ _ _ => ⟨rfl, rfl⟩)).step ?_
      rintro _ _ _ _ ⟨rfl, rfl⟩
      by_cases h1 : ash.val = 0
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        refine (SemBWP.pure (a := x) (Post := fun y n' _ => x = y ∧ n = n') (fun _ _ _ => ⟨rfl, rfl⟩)).step ?_
        rintro _ _ _ _ ⟨rfl, rfl⟩
        exact shiftTerm_rsm_and rot ash m (Nat.le_refl _) hx (by rw [hrot0 h0, hash0 _ h1])
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        refine (SemBWP.of_semWP (wp_emitShift _ hx)).step fun s n₂ _ _ ⟨hn₂, hsid, _, hsv⟩ => ?_
        exact shiftTerm_rsm_and rot ash m (Nat.le_of_lt hn₂) hsid (by rw [hrot0 h0]; exact hsv)
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_emitShift _ hx)).step fun r n₁ _ _ ⟨hn₁, hrid, _, hrv⟩ => ?_
      by_cases h1 : ash.val = 0
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        refine (SemBWP.pure (a := r) (Post := fun y n' _ => r = y ∧ n₁ = n') (fun _ _ _ => ⟨rfl, rfl⟩)).step ?_
        rintro _ _ _ _ ⟨rfl, rfl⟩
        exact shiftTerm_rsm_and rot ash m (Nat.le_of_lt hn₁) hrid (by rw [hash0 _ h1]; exact hrv)
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
        refine (SemBWP.of_semWP (wp_emitShift _ hrid)).step fun s n₂ _ _ ⟨hn₂, hsid, _, hsv⟩ => ?_
        exact shiftTerm_rsm_and rot ash m (by omega) hsid (by rw [← hrv]; exact hsv)
  | sll s | srl s | sar s | rotr32 s | rotr64 s | sll32 s | srl32 s =>
    refine (SemBWP.of_semWP (wp_emitShift _ hx)).weaken ?_
    intro o _ _ _ ⟨hn, ho, _, hv⟩
    exact ⟨Nat.le_of_lt hn, ho, hv.trans (WordCompile.slabShiftToWord_eval _ _)⟩

private theorem linearGo_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {w : Nat → Wire} :
    ∀ (ts : List (Nat × SlabShiftOp)) {acc : Wire} {n : Nat} {es : ESt},
      (∀ i, (w i).id < n) → acc.id < n →
      SemBWP mem sponge CallOk V g true n es (linearGo w acc ts) (fun o n' _ =>
        n ≤ n' ∧ o.id < n' ∧
        V o.id = ts.foldl (fun a t => a ^^^ t.2.eval (V (w t.1).id)) (V acc.id))
  | [], acc, n, es, _, hacc => .pure fun _ _ _ => ⟨Nat.le_refl _, hacc, rfl⟩
  | (i, op) :: rest, acc, n, es, hw, hacc => by
    unfold linearGo
    refine (shiftTerm_bwp (hw i) op).step ?_
    intro v n₁ _ l₁ ⟨hn₁, hvid, hvv⟩
    refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le hacc l₁) hvid)).step ?_
    intro a n₂ _ l₂ ⟨hn₂, haid, _, hav⟩
    have hm : n ≤ n₂ := Nat.le_trans hn₁ (Nat.le_of_lt hn₂)
    refine (linearGo_bwp rest (fun j => Nat.lt_of_lt_of_le (hw j) hm) haid).weaken ?_
    intro o n₃ _ _ ⟨hn₃, hoid, hov⟩
    refine ⟨Nat.le_trans hm hn₃, hoid, ?_⟩
    rw [hov, hav, hvv]; rfl

private theorem linear_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {w : Nat → Wire} {n : Nat} {es : ESt}
    (hw : ∀ i, (w i).id < n) (l : SlabLin) :
    SemBWP mem sponge CallOk V g true n es (linear w l) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ V o.id = l.eval (fun i => V (w i).id)) := by
  unfold linear
  refine (SemBWP.of_semWP (wp_constW l.constWord)).step ?_
  intro a n₁ _ l₁ ⟨hn₁, haid, _, hav⟩
  refine (linearGo_bwp l.terms (fun j => Nat.lt_of_lt_of_le (hw j) l₁) haid).weaken ?_
  intro o n₂ _ _ ⟨hn₂, hoid, hov⟩
  exact ⟨Nat.le_trans (Nat.le_of_lt hn₁) hn₂, hoid, by rw [hov, hav]; rfl⟩

private theorem checkAndRows_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {w : Nat → Wire} :
    ∀ (rs : List SlabAndRow) {n : Nat} {es : ESt},
      (∀ i, (w i).id < n) →
      SemBWP mem sponge CallOk V g true n es (checkAndRows w rs) (fun _ n' _ =>
        n ≤ n' ∧ ∀ r ∈ rs, MosaicVkRegistry.checkAndRow r (fun i => V (w i).id) = true)
  | [], n, es, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | r :: rs, n, es, hw => by
    unfold checkAndRows
    refine (linear_bwp hw r.a).step ?_
    intro a n₁ _ l₁ ⟨hn₁, haid, hav⟩
    refine (linear_bwp (fun j => Nat.lt_of_lt_of_le (hw j) l₁) r.b).step ?_
    intro b n₂ _ l₂ ⟨hn₂, hbid, hbv⟩
    refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le haid l₂) hbid)).step ?_
    intro ab n₃ _ l₃ ⟨hn₃, habid, _, habv⟩
    have hm3 : n ≤ n₃ := by omega
    refine (linear_bwp (fun j => Nat.lt_of_lt_of_le (hw j) hm3) r.c).step ?_
    intro c n₄ _ l₄ ⟨hn₄, hcid, hcv⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le habid l₄) hcid)).step ?_
    intro _ n₅ _ l₅ ⟨hn₅, _, heq⟩
    have hm5 : n ≤ n₅ := by omega
    refine (checkAndRows_bwp rs (fun j => Nat.lt_of_lt_of_le (hw j) hm5)).weaken ?_
    intro _ n₆ _ _ ⟨hn₆, hrest⟩
    refine ⟨Nat.le_trans hm5 hn₆, fun row hmem => ?_⟩
    rcases List.mem_cons.1 hmem with hrow | htail
    · subst hrow
      have h0 : (row.a.eval (fun i => V (w i).id) &&& row.b.eval (fun i => V (w i).id)) =
          row.c.eval (fun i => V (w i).id) := by
        have := heq rfl
        rwa [habv, hav, hbv, hcv] at this
      unfold MosaicVkRegistry.checkAndRow
      rw [beq_iff_eq, h0, BitVec.xor_self]
    · exact hrest row htail

private theorem mul_lo_hi_exact (a b : Word) :
    a.toNat * b.toNat = (low a b).toNat + 2 ^ 64 * (high a b).toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    exact Nat.div_lt_of_lt_mul this
  unfold low high
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hprod, Nat.add_comm]
  exact (Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)).symm

private theorem checkMulRows_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {w : Nat → Wire} :
    ∀ (rs : List SlabMul64Row) {n : Nat} {es : ESt},
      (∀ i, (w i).id < n) →
      SemBWP mem sponge CallOk V g true n es (checkMulRows w rs) (fun _ n' _ =>
        n ≤ n' ∧ ∀ r ∈ rs, MosaicVkRegistry.checkMulRow r (fun i => V (w i).id) = true)
  | [], n, es, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | r :: rs, n, es, hw => by
    unfold checkMulRows
    refine (linear_bwp hw r.lhs).step ?_
    intro lhs n₁ _ l₁ ⟨hn₁, hlhs, hlv⟩
    refine (linear_bwp (fun j => Nat.lt_of_lt_of_le (hw j) l₁) r.rhs).step ?_
    intro rhs n₂ _ l₂ ⟨hn₂, hrhs, hrv⟩
    refine (SemBWP.of_semWP (wp_mulW (Nat.lt_of_lt_of_le hlhs l₂) hrhs)).step ?_
    intro p n₃ _ l₃ ⟨hn₃, ⟨hp1, hp2⟩, hlo, hhi⟩
    have hm3 : n ≤ n₃ := by omega
    refine (linear_bwp (fun j => Nat.lt_of_lt_of_le (hw j) hm3) r.lo).step ?_
    intro elo n₄ _ l₄ ⟨hn₄, helo, helov⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hp1 l₄) helo)).step ?_
    intro _ n₅ _ l₅ ⟨hn₅, _, heqlo⟩
    have hm5 : n ≤ n₅ := by omega
    refine (linear_bwp (fun j => Nat.lt_of_lt_of_le (hw j) hm5) r.hi).step ?_
    intro ehi n₆ _ l₆ ⟨hn₆, hehi, hehiv⟩
    refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le hp2 (by omega)) hehi)).step ?_
    intro _ n₇ _ l₇ ⟨hn₇, _, heqhi⟩
    have hm7 : n ≤ n₇ := by omega
    refine (checkMulRows_bwp rs (fun j => Nat.lt_of_lt_of_le (hw j) hm7)).weaken ?_
    intro _ n₈ _ _ ⟨hn₈, hrest⟩
    refine ⟨Nat.le_trans hm7 hn₈, fun row hmem => ?_⟩
    rcases List.mem_cons.1 hmem with hrow | htail
    · subst hrow
      have e1 : low (row.lhs.eval (fun i => V (w i).id)) (row.rhs.eval (fun i => V (w i).id)) =
          row.lo.eval (fun i => V (w i).id) := by
        rw [← hlv, ← hrv, ← hlo, ← helov]; exact heqlo rfl
      have e2 : high (row.lhs.eval (fun i => V (w i).id)) (row.rhs.eval (fun i => V (w i).id)) =
          row.hi.eval (fun i => V (w i).id) := by
        rw [← hlv, ← hrv, ← hhi, ← hehiv]; exact heqhi rfl
      unfold MosaicVkRegistry.checkMulRow
      rw [beq_iff_eq, ← e1, ← e2]
      exact mul_lo_hi_exact _ _
    · exact hrest row htail

private theorem checkRows_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {w : Nat → Wire} {n : Nat} {es : ESt}
    (c : SlabCircuit) (hw : ∀ i, (w i).id < n) :
    SemBWP mem sponge CallOk V g true n es (checkRows c w) (fun _ n' _ =>
      n ≤ n' ∧
      c.allAndRows.all (MosaicVkRegistry.checkAndRow · (fun i => V (w i).id)) = true ∧
      c.mulRows.all (MosaicVkRegistry.checkMulRow · (fun i => V (w i).id)) = true) := by
  unfold checkRows
  refine (checkAndRows_bwp c.allAndRows hw).step ?_
  intro _ n₁ _ l₁ ⟨hn₁, hand⟩
  refine (checkMulRows_bwp c.mulRows (fun j => Nat.lt_of_lt_of_le (hw j) l₁)).weaken ?_
  intro _ n₂ _ _ ⟨hn₂, hmul⟩
  exact ⟨Nat.le_trans hn₁ hn₂, List.all_eq_true.2 hand, List.all_eq_true.2 hmul⟩

private theorem commitGo_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {w : Nat → Wire}
    (hs : IsComp H Q sponge) :
    ∀ (idxs : List Nat) {d : DW} {n : Nat} {es : ESt},
      (∀ i, (w i).id < n) → d.Lt n →
      SemBWP mem sponge CallOk V g true n es (commitGo w d idxs) (fun o n' _ =>
        n ≤ n' ∧ o.Lt n' ∧
        o.v V = chainFrom H (d.v V) (idxs.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩))
  | [], d, n, es, _, hd => .pure fun _ _ _ => ⟨Nat.le_refl _, hd, rfl⟩
  | i :: is, d, n, es, hw, hd => by
    unfold commitGo
    have hblk : DW.Lt ⟨w (4 * i), w (4 * i + 1), w (4 * i + 2), w (4 * i + 3)⟩ n :=
      ⟨hw _, hw _, hw _, hw _⟩
    refine (hashD_bwp hs hd hblk).step ?_
    intro d' n₁ _ l₁ ⟨hn₁, hd', hdv⟩
    refine (commitGo_bwp hs is (fun j => Nat.lt_of_lt_of_le (hw j) l₁) hd').weaken ?_
    intro o n₂ _ _ ⟨hn₂, ho, hov⟩
    refine ⟨Nat.le_trans hn₁ hn₂, ho, ?_⟩
    rw [hov, (hdv rfl).1]
    rfl

private theorem getD_array_map {V : Nat → Word} {zero : Wire} (hz : V zero.id = 0#64)
    (words : List Wire) (k : Nat) :
    V (words.toArray[k]?.getD zero).id = (words.map fun x => V x.id).getD k 0#64 := by
  by_cases h : k < words.length
  · have ha : k < words.toArray.size := by simpa using h
    rw [Array.getElem?_eq_getElem ha, Option.getD_some]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some]
    rfl
  · have ha : ¬ k < words.toArray.size := by simpa using h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt ha), Option.getD_none, hz]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt h),
      Option.map_none, Option.getD_none]

private theorem commit_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) {words : List Wire} {zero : Wire}
    (hw : ∀ x ∈ words, x.id < n) (hz : zero.id < n) (hzv : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (commit words zero) (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ o.v V = mosaicStateRoot H (words.map fun x => V x.id)) := by
  unfold commit
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 words.length))).step ?_
  intro nw n₁ _ l₁ ⟨hn₁, hnid, _, hnv⟩
  have hlt : ∀ (i : Nat), (words.toArray[i]?.getD zero).id < n₁ := by
    intro i
    by_cases h : i < words.toArray.size
    · rw [Array.getElem?_eq_getElem h, Option.getD_some]
      have hm : words.toArray[i] ∈ words := by
        simp
      exact Nat.lt_of_lt_of_le (hw _ hm) l₁
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact Nat.lt_of_lt_of_le hz l₁
  have hd : DW.Lt ⟨nw, zero, zero, zero⟩ n₁ :=
    ⟨hnid, Nat.lt_of_lt_of_le hz l₁, Nat.lt_of_lt_of_le hz l₁, Nat.lt_of_lt_of_le hz l₁⟩
  refine (commitGo_bwp hs (List.range ((words.length + 3) / 4)) hlt hd).weaken ?_
  intro o n₂ _ _ ⟨hn₂, ho, hov⟩
  refine ⟨Nat.le_trans (Nat.le_of_lt hn₁) hn₂, ho, ?_⟩
  rw [hov]
  unfold mosaicStateRoot
  have hd0 : DW.v V ⟨nw, zero, zero, zero⟩ = ⟨w64 (words.map fun x => V x.id).length, 0#64, 0#64, 0#64⟩ := by
    simp [DW.v, hnv, hzv, w64]
  rw [hd0, List.length_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [getD_array_map hzv words]

private theorem spinePtr_cons (mem : Heap) {p v q : Word} (h : mem p = (v, q)) :
    ∀ j, spinePtr mem p (j + 1) = spinePtr mem q j
  | 0 => by simp [spinePtr, h]
  | j + 1 => by
    show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem q j)).2
    rw [spinePtr_cons mem h j]

private theorem spineWord_cons (mem : Heap) {p v q : Word} (h : mem p = (v, q)) :
    spineWord mem p 0 = v ∧ ∀ j, spineWord mem p (j + 1) = spineWord mem q j :=
  ⟨by simp [spineWord, spinePtr, h], fun j => by simp [spineWord, spinePtr_cons mem h j]⟩

private theorem packOutsGo_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (xs : List Wire) (acc : List Word) {tail : Wire} {n : Nat} {es : ESt},
      (∀ x ∈ xs, x.id < n) → tail.id < n →
      (∀ j, j < acc.length → spineWord mem (V tail.id) j = acc.getD j 0#64) →
      SemBWP mem sponge CallOk V g true n es (packOutsGo tail xs) (fun o n' _ =>
        n ≤ n' ∧ o.id < n' ∧
        ∀ j, j < (xs.reverse.map (fun x => V x.id) ++ acc).length →
          spineWord mem (V o.id) j = (xs.reverse.map (fun x => V x.id) ++ acc).getD j 0#64)
  | [], acc, tail, n, es, _, htail, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, htail, by simpa using hacc⟩
  | x :: xs, acc, tail, n, es, hxs, htail, hacc => by
    unfold packOutsGo
    refine (bwp_consAllocW (hxs x List.mem_cons_self) htail).step ?_
    intro c n₁ _ l₁ ⟨hn₁, hcid, hmem, _⟩
    have hmem' := hmem rfl
    have hsp := spineWord_cons mem hmem'
    have hacc' : ∀ j, j < (V x.id :: acc).length →
        spineWord mem (V c.fromConsPtr.id) j = (V x.id :: acc).getD j 0#64 := by
      intro j hj
      dsimp only [W.fromConsPtr]
      cases j with
      | zero => exact hsp.1
      | succ j =>
        rw [hsp.2 j]
        exact hacc j (by simpa using hj)
    refine (packOutsGo_bwp xs (V x.id :: acc)
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) l₁) hcid hacc').weaken ?_
    intro o n₂ _ _ ⟨hn₂, hoid, ho⟩
    have heq : (x :: xs).reverse.map (fun y => V y.id) ++ acc =
        xs.reverse.map (fun y => V y.id) ++ (V x.id :: acc) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [heq]
    exact ⟨Nat.le_trans (Nat.le_of_lt hn₁) hn₂, hoid, ho⟩

private theorem packOuts_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {post : DW} {outs : List Wire} {zero : Wire}
    (hp : post.Lt n) (ho : ∀ x ∈ outs, x.id < n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (packOuts post outs zero) (fun r n' _ =>
      n ≤ n' ∧ r.id < n' ∧
      recAt mem (mem (V r.id)).1 = post.v V ∧
      ∀ j, j < outs.length → spineWord mem (mem (V r.id)).2 j = (outs.map fun x => V x.id).getD j 0#64) := by
  unfold packOuts
  refine (allocD_bwp hp).step ?_
  intro root n₁ _ l₁ ⟨hn₁, hroot, hrec⟩
  have hrev : ∀ x ∈ outs.reverse, x.id < n₁ := fun x hx =>
    Nat.lt_of_lt_of_le (ho x (List.mem_reverse.1 hx)) l₁
  refine (packOutsGo_bwp outs.reverse [] hrev (Nat.lt_of_lt_of_le hz l₁) (by simp)).step ?_
  intro tail n₂ _ l₂ ⟨hn₂, htail, hsp⟩
  refine (bwp_consAllocW (Nat.lt_of_lt_of_le hroot l₂) htail).step ?_
  intro ret n₃ _ _ ⟨hn₃, hret, hmem, _⟩
  refine .pure fun _ _ _ => ⟨by omega, hret, ?_, ?_⟩
  · dsimp only [W.fromConsPtr, W.fromHashPtr]
    rw [hmem rfl]; exact hrec rfl
  · intro j hj
    dsimp only [W.fromConsPtr, W.fromHashPtr]
    rw [hmem rfl]
    have hsp' := hsp j (by simpa using hj)
    simpa [List.reverse_reverse] using hsp'

private theorem readWordsGo_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (idxs : List Nat) (acc : Array Wire) {n : Nat} {es : ESt},
      (∀ x ∈ acc, x.id < n) →
      SemBWP mem sponge CallOk V g true n es (readWordsGo acc idxs) (fun arr n' _ =>
        n ≤ n' ∧ ∀ x ∈ arr, x.id < n')
  | [], acc, n, es, hacc => .pure fun _ _ _ => ⟨Nat.le_refl _, hacc⟩
  | i :: is, acc, n, es, hacc => by
    unfold readWordsGo
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 i))).step ?_
    intro p n₁ _ l₁ ⟨hn₁, hpid, _, _⟩
    refine (bwp_consReadW (p := p.toConsPtr) hpid).step ?_
    intro r n₂ _ l₂ ⟨hn₂, hr1, hr2, _, _⟩
    have hm2 : n ≤ n₂ := by omega
    have hacc' : ∀ x ∈ (acc.push r.1).push r.2, x.id < n₂ := by
      intro x hx
      rw [Array.mem_push] at hx
      rcases hx with hx | rfl
      · rw [Array.mem_push] at hx
        rcases hx with hx | rfl
        · exact Nat.lt_of_lt_of_le (hacc x hx) hm2
        · exact hr1
      · exact hr2
    refine (readWordsGo_bwp is ((acc.push r.1).push r.2) hacc').weaken ?_
    intro arr n₃ _ _ ⟨hn₃, harr⟩
    exact ⟨Nat.le_trans hm2 hn₃, harr⟩

/-! ## 3. Public-word splitting helpers -/

private theorem split_state_only {α : Type} (xs : List α) (states : Nat) (h : 2 * states ≤ xs.length) :
    let start := xs.length - 2 * states
    let args := xs.take start
    let pre := (xs.drop start).take states
    let post := (xs.drop start).drop states
    args.length = start ∧ pre.length = states ∧ post.length = states ∧
      args ++ pre ++ post = xs := by
  intro start args pre post
  have h1 : args.length = start := by simp [args, start]
  have h2 : pre.length = states := by simp [pre, start]; omega
  have h3 : post.length = states := by simp [post, start]; omega
  have h4 : args ++ pre ++ post = xs := by
    rw [List.append_assoc]
    show xs.take start ++ ((xs.drop start).take states ++ (xs.drop start).drop states) = xs
    rw [List.take_append_drop, List.take_append_drop]
  exact ⟨h1, h2, h3, h4⟩

private theorem drop_take_succ {α : Type} [Inhabited α] (xs : List α) (base n : Nat)
    (h : base + n + 1 ≤ xs.length) :
    (xs.drop base).take (n + 1) = xs.getD base default :: (xs.drop (base + 1)).take n := by
  have hlt : base < xs.length := by omega
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

private theorem take_16_eq {α : Type} [Inhabited α] (xs : List α) (base : Nat)
    (h : base + 16 ≤ xs.length) :
    (xs.drop base).take 16 =
      [xs.getD (base + 0) default, xs.getD (base + 1) default, xs.getD (base + 2) default,
       xs.getD (base + 3) default, xs.getD (base + 4) default, xs.getD (base + 5) default,
       xs.getD (base + 6) default, xs.getD (base + 7) default, xs.getD (base + 8) default,
       xs.getD (base + 9) default, xs.getD (base + 10) default, xs.getD (base + 11) default,
       xs.getD (base + 12) default, xs.getD (base + 13) default, xs.getD (base + 14) default,
       xs.getD (base + 15) default] := by
  rw [drop_take_succ xs base 15 (by omega),
      drop_take_succ xs (base + 1) 14 (by omega),
      drop_take_succ xs (base + 2) 13 (by omega),
      drop_take_succ xs (base + 3) 12 (by omega),
      drop_take_succ xs (base + 4) 11 (by omega),
      drop_take_succ xs (base + 5) 10 (by omega),
      drop_take_succ xs (base + 6) 9 (by omega),
      drop_take_succ xs (base + 7) 8 (by omega),
      drop_take_succ xs (base + 8) 7 (by omega),
      drop_take_succ xs (base + 9) 6 (by omega),
      drop_take_succ xs (base + 10) 5 (by omega),
      drop_take_succ xs (base + 11) 4 (by omega),
      drop_take_succ xs (base + 12) 3 (by omega),
      drop_take_succ xs (base + 13) 2 (by omega),
      drop_take_succ xs (base + 14) 1 (by omega),
      drop_take_succ xs (base + 15) 0 (by omega),
      List.take_zero]
  simp only [Nat.add_zero]

private theorem getD_map_val {val : Nat → Word} (idxs : List Nat) (k : Nat) (hk : k < idxs.length) :
    (idxs.map val).getD k 0#64 = val (idxs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]

/-! ## 4. Region contract and state-entry soundness -/

/-- State-only accepted statement of `mosaicBook c states none` (`StateAbi ⟨4, 3⟩`). -/
def Accepted (H : Comp) (c : SlabCircuit) (states : Nat) (pre terms post : Dg)
    (outs : List Word) : Prop :=
  terms = mosaicTerms c ∧
  ∃ (args preW postW : List Word) (w : Nat → Word),
    args.length = c.pubIoWords.length - 2 * states ∧
    preW.length = states ∧ postW.length = states ∧
    MosaicVkRegistry.checkBaseSat c (args ++ preW ++ postW) w = true ∧
    pre = mosaicStateRoot H preW ∧
    post = mosaicStateRoot H postW ∧
    outs = [0#64, 0#64, 0#64]

/-- Signed payment salt blocks opened by `--mosaic-payment-leg`. -/
def paymentSaltBlocks (account vk before after : Dg) (nonce cash asset amount : Word) : List Dg :=
  [⟨0x3154524f50515353#64, 0#64, 0#64, 0#64⟩, account, vk, before, after, ⟨nonce, cash, asset, amount⟩]

/-- A one- or two-leg payment opening verified by `checkPayment`. -/
def PaymentOpening (H : Comp) (Q : Asked) (tx account vk before after : Dg)
    (nonce cash asset amount : Word) (peer : Option Dg) : Prop :=
  let blocks := paymentSaltBlocks account vk before after nonce cash asset amount
  let salt := chain H blocks
  let keys := H salt Dg.zero :: account :: peer.toList
  ChainIn H Q Dg.zero blocks ∧ Q salt Dg.zero ∧ ChainIn H Q Dg.zero keys ∧ chain H keys = tx

/-- A one- or two-leg payment opening whose salt key is derived in-circuit as
`boundKey H names terms asset` from the circuit's pinned `SSQMOSVK1` terms and asset. -/
def BoundPaymentOpening (H : Comp) (Q : Asked) (tx account names terms before after : Dg)
    (nonce cash asset amount : Word) (peer : Option Dg) : Prop :=
  let keyHead : Dg := ⟨23#64, asset, 0#64, 0#64⟩
  let keyBlocks : List Dg := [names, terms] ++ List.replicate keyDepth ⟨19#64, 0#64, 0#64, 0#64⟩
  ChainIn H Q keyHead keyBlocks ∧
  PaymentOpening H Q tx account (chainFrom H keyHead keyBlocks) before after nonce cash asset amount peer

private theorem bitvec_ofNat_uint64_toNat (a : UInt64) : BitVec.ofNat 64 a.toNat = a.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt a.toBitVec.isLt

private theorem checkPayment_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {numWords n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) {pub : Nat → Wire} (asset : UInt64) {post : DW} {zero : Wire}
    (hpub : ∀ off, (pub off).id < n) (hdw2 : DW.Lt (dwAt 2) n) (hdw6 : DW.Lt (dwAt 6) n)
    (hpost : post.Lt n) (hz : zero.id < n) (hzv : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (checkPayment numWords pub asset post zero)
      (fun _ n' _ => n ≤ n' ∧
        ∃ names peer, BoundPaymentOpening H Q
          ⟨V (pub 0).id, V (pub 1).id, V (pub 2).id, V (pub 3).id⟩
          ⟨V (pub 6).id, V (pub 7).id, V (pub 8).id, V (pub 9).id⟩
          names (DW.v V (dwAt 6)) (DW.v V (dwAt 2)) (post.v V)
          (V (pub 4).id) (V (pub 14).id) asset.toBitVec (V (pub 15).id) peer) := by
  unfold checkPayment
  have hpair : ∀ (i m : Nat) (es0 : ESt),
      SemBWP mem sponge CallOk V g true m es0
        (do let p ← constW (BitVec.ofNat 64 (2 * ((numWords + 3) / 4) + i))
            consReadW p.toConsPtr)
        (fun r m' _ => m ≤ m' ∧ r.1.id < m' ∧ r.2.id < m') := by
    intro i m es0
    refine (SemBWP.of_semWP (wp_constW _)).step fun p m1 _ _ ⟨hm1, hp, _, _⟩ => ?_
    refine (bwp_consReadW (p := p.toConsPtr) hp).weaken fun r m2 _ _ ⟨hm2, h1, h2, _, _⟩ => ?_
    exact ⟨by omega, h1, h2⟩
  refine (hpair 0 n es).step fun r0 n2 _ l2 ⟨_, hk0, hk1⟩ => ?_
  refine (hpair 1 n2 _).step fun r1 n4 _ l4 ⟨_, hk2, hk3⟩ => ?_
  refine (hpair 2 n4 _).step fun r2 n6 _ l6 ⟨_, hpr0, hpr1⟩ => ?_
  refine (hpair 3 n6 _).step fun r3 n8 _ l8 ⟨_, hpr2, hpr3⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 asset.toNat))).step fun idW n9 _ l9 ⟨_, hidW, _, hidWv⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 23#64)).step fun headW n9a _ l9a ⟨_, hheadW, _, hheadWv⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 19#64)).step fun tailW n9b _ l9b ⟨_, htailW, _, htailWv⟩ => ?_
  have hn9b : n ≤ n9b := by omega
  let namesW : DW := ⟨r0.1, r0.2, r1.1, r1.2⟩
  let peerW : DW := ⟨r2.1, r2.2, r3.1, r3.2⟩
  have hz9b : zero.id < n9b := Nat.lt_of_lt_of_le hz hn9b
  have hid9b : idW.id < n9b := Nat.lt_of_lt_of_le hidW (by omega)
  have hhead9b : headW.id < n9b := Nat.lt_of_lt_of_le hheadW (by omega)
  have hkeyHead9b : DW.Lt ⟨headW, idW, zero, zero⟩ n9b := ⟨hhead9b, hid9b, hz9b, hz9b⟩
  have hnames9b : namesW.Lt n9b :=
    ⟨Nat.lt_of_lt_of_le hk0 (by omega), Nat.lt_of_lt_of_le hk1 (by omega),
     Nat.lt_of_lt_of_le hk2 (by omega), Nat.lt_of_lt_of_le hk3 (by omega)⟩
  have hkeyBlocks9b : ∀ y ∈ ([namesW, dwAt 6] ++ List.replicate keyDepth ⟨tailW, zero, zero, zero⟩ : List DW),
      y.Lt n9b := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hnames9b
      · exact hdw6.mono hn9b
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      exact ⟨htailW, hz9b, hz9b, hz9b⟩
  refine (chainM_bwp hs _ hkeyHead9b hkeyBlocks9b).step fun vkW n9c _ l9c ⟨_, hvkLt, hvkV⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3154524f50515353#64)).step fun tag n10 _ l10 ⟨_, htag, _, htagv⟩ => ?_
  have hn10 : n ≤ n10 := by omega
  let empty : DW := ⟨zero, zero, zero, zero⟩
  let acct : DW := ⟨pub 6, pub 7, pub 8, pub 9⟩
  let tx : DW := ⟨pub 0, pub 1, pub 2, pub 3⟩
  have hz10 : zero.id < n10 := Nat.lt_of_lt_of_le hz hn10
  have hempty10 : empty.Lt n10 := ⟨hz10, hz10, hz10, hz10⟩
  have hacct10 : acct.Lt n10 :=
    ⟨Nat.lt_of_lt_of_le (hpub 6) hn10, Nat.lt_of_lt_of_le (hpub 7) hn10,
     Nat.lt_of_lt_of_le (hpub 8) hn10, Nat.lt_of_lt_of_le (hpub 9) hn10⟩
  have htx10 : tx.Lt n10 :=
    ⟨Nat.lt_of_lt_of_le (hpub 0) hn10, Nat.lt_of_lt_of_le (hpub 1) hn10,
     Nat.lt_of_lt_of_le (hpub 2) hn10, Nat.lt_of_lt_of_le (hpub 3) hn10⟩
  have hvk10 : vkW.Lt n10 := hvkLt.mono l10
  have hpeer10 : peerW.Lt n10 :=
    ⟨Nat.lt_of_lt_of_le hpr0 (by omega), Nat.lt_of_lt_of_le hpr1 (by omega),
     Nat.lt_of_lt_of_le hpr2 (by omega), Nat.lt_of_lt_of_le hpr3 (by omega)⟩
  have hblocks10 : ∀ y ∈ ([⟨tag, zero, zero, zero⟩, acct, vkW, dwAt 2, post,
      ⟨pub 4, pub 14, idW, pub 15⟩] : List DW), y.Lt n10 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨htag, hz10, hz10, hz10⟩
    · exact hacct10
    · exact hvk10
    · exact hdw2.mono hn10
    · exact hpost.mono hn10
    · exact ⟨Nat.lt_of_lt_of_le (hpub 4) hn10, Nat.lt_of_lt_of_le (hpub 14) hn10,
        Nat.lt_of_lt_of_le hidW (by omega), Nat.lt_of_lt_of_le (hpub 15) hn10⟩
  refine (chainM_bwp hs _ hempty10 hblocks10).step fun salt n11 _ l11 ⟨_, hsaltLt, hsaltV⟩ => ?_
  refine (hashD_bwp hs hsaltLt (hempty10.mono l11)).step fun h0 n12 _ l12 ⟨_, hh0Lt, hh0V⟩ => ?_
  have hkeys12 : ∀ y ∈ ([h0, acct] : List DW), y.Lt n12 := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hh0Lt
    · exact hacct10.mono (by omega)
  refine (chainM_bwp hs _ (hempty10.mono (by omega)) hkeys12).step fun alone n13 _ l13 ⟨_, haloneLt, haloneV⟩ => ?_
  refine (hashD_bwp hs haloneLt (hpeer10.mono (by omega))).step fun both n14 _ l14 ⟨_, hbothLt, hbothV⟩ => ?_
  refine (eqDM_bwp (htx10.mono (by omega)) (haloneLt.mono l14)).step fun eq n15 _ l15 ⟨_, heqLt, heqV⟩ => ?_
  refine (muxD_bwp heqLt (haloneLt.mono (by omega)) (hbothLt.mono l15)).step fun chosen n16 _ l16 ⟨_, hchLt, hchV⟩ => ?_
  refine (sameD_bwp (htx10.mono (by omega)) hchLt).weaken ?_
  intro _ n17 _ _ ⟨_, hsame⟩
  have hemptyV : empty.v V = Dg.zero := by simp [empty, DW.v, Dg.zero, hzv]
  have hidEq : V idW.id = asset.toBitVec := hidWv.trans (bitvec_ofNat_uint64_toNat asset)
  obtain ⟨hvkEq, hvkChain⟩ := hvkV rfl
  have hkeyHeadV : DW.v V ⟨headW, idW, zero, zero⟩ = ⟨23#64, asset.toBitVec, 0#64, 0#64⟩ := by
    simp only [DW.v, hheadWv, hidEq, hzv]
  have hkeyBlocksV : ([namesW, dwAt 6] ++ List.replicate keyDepth ⟨tailW, zero, zero, zero⟩ : List DW).map (DW.v V) =
      [namesW.v V, DW.v V (dwAt 6)] ++ List.replicate keyDepth ⟨19#64, 0#64, 0#64, 0#64⟩ := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, DW.v, htailWv, hzv]
  rw [hkeyHeadV, hkeyBlocksV] at hvkEq hvkChain
  refine ⟨by omega, namesW.v V, ?_⟩
  obtain ⟨hsaltEq, hsaltChain⟩ := hsaltV rfl
  obtain ⟨hh0Eq, hh0Q⟩ := hh0V rfl
  obtain ⟨haloneEq, haloneChain⟩ := haloneV rfl
  obtain ⟨hbothEq, hbothQ⟩ := hbothV rfl
  have hblocksEq : ([⟨tag, zero, zero, zero⟩, acct, vkW, dwAt 2, post,
      ⟨pub 4, pub 14, idW, pub 15⟩] : List DW).map (DW.v V) =
      paymentSaltBlocks (acct.v V) (vkW.v V) (DW.v V (dwAt 2)) (post.v V)
        (V (pub 4).id) (V (pub 14).id) asset.toBitVec (V (pub 15).id) := by
    simp only [List.map_cons, List.map_nil, paymentSaltBlocks, DW.v, htagv, hzv, hidEq]
  rw [hemptyV, hblocksEq] at hsaltEq hsaltChain
  have hsaltEq' : salt.v V = chain H (paymentSaltBlocks (acct.v V) (vkW.v V) (DW.v V (dwAt 2)) (post.v V)
      (V (pub 4).id) (V (pub 14).id) asset.toBitVec (V (pub 15).id)) := hsaltEq
  rw [hemptyV, hsaltEq'] at hh0Eq hh0Q
  have hkeysAlone : ([h0, acct] : List DW).map (DW.v V) = [H (chain H (paymentSaltBlocks (acct.v V) (vkW.v V)
      (DW.v V (dwAt 2)) (post.v V) (V (pub 4).id) (V (pub 14).id) asset.toBitVec (V (pub 15).id))) Dg.zero, acct.v V] := by
    simp only [List.map_cons, List.map_nil, hh0Eq]
  rw [hemptyV, hkeysAlone] at haloneEq haloneChain
  have htxEq : tx.v V = chosen.v V := hsame rfl
  rw [hchV, heqV, maskOf_getLsbD_zero] at htxEq
  by_cases hta : tx.v V = alone.v V
  · refine ⟨none, hvkChain, ?_⟩
    rw [← hvkEq]
    exact ⟨hsaltChain, hh0Q, haloneChain, haloneEq.symm.trans hta.symm⟩
  · have hdec : decide (tx.v V = alone.v V) = false := decide_eq_false hta
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at htxEq
    let blks := paymentSaltBlocks (acct.v V) (vkW.v V) (DW.v V (dwAt 2)) (post.v V)
      (V (pub 4).id) (V (pub 14).id) asset.toBitVec (V (pub 15).id)
    refine ⟨some (peerW.v V), hvkChain, ?_⟩
    rw [← hvkEq]
    refine ⟨hsaltChain, hh0Q, ?_, ?_⟩
    · show ChainIn H Q Dg.zero ([H (chain H blks) Dg.zero, acct.v V] ++ [peerW.v V])
      rw [ChainIn.append]
      refine ⟨haloneChain, ?_, trivial⟩
      change Q (chainFrom H Dg.zero [H (chain H blks) Dg.zero, acct.v V]) (peerW.v V)
      rw [← haloneEq]
      exact hbothQ
    · show chain H ([H (chain H blks) Dg.zero, acct.v V] ++ [peerW.v V]) = tx.v V
      simp only [chain, chainFrom_append]
      change H (chainFrom H Dg.zero [H (chain H blks) Dg.zero, acct.v V]) (peerW.v V) = tx.v V
      rw [← haloneEq, ← hbothEq, ← htxEq]

/-- Bound custody-port accepted statement of `mosaicBook c states (some a) payment` (`StateAbi ⟨4, 17⟩`). -/
def PortAccepted (H : Comp) (c : SlabCircuit) (states : Nat) (a : UInt64)
    (pre terms post : Dg) (outs : List Word) : Prop :=
  terms = mosaicTerms c ∧
  ∃ (args preW postW : List Word) (tx key inst : Dg) (nonce slot cash amount : Word) (w : Nat → Word),
    args.length + boundContextWords = c.pubIoWords.length - 2 * states ∧
    preW.length = states ∧ postW.length = states ∧
    Small cash ∧ Small amount ∧ (a = 0 → amount = 0#64) ∧
    MosaicVkRegistry.checkBaseSat c
      ((args ++ (tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount])) ++ preW ++ postW)
      w = true ∧
    pre = mosaicStateRoot H preW ∧
    post = mosaicStateRoot H postW ∧
    outs = [0#64, cash, amount] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words

/-- Bound custody-port accepted statement with signed payment opening (`payment = true`). -/
def PaymentAccepted (H : Comp) (Q : Asked) (c : SlabCircuit) (states : Nat) (a : UInt64)
    (pre terms post : Dg) (outs : List Word) : Prop :=
  terms = mosaicTerms c ∧
  ∃ (args preW postW : List Word) (tx key inst : Dg) (nonce slot cash amount : Word) (w : Nat → Word),
    args.length + boundContextWords = c.pubIoWords.length - 2 * states ∧
    preW.length = states ∧ postW.length = states ∧
    Small cash ∧ Small amount ∧ (a = 0 → amount = 0#64) ∧
    MosaicVkRegistry.checkBaseSat c
      ((args ++ (tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount])) ++ preW ++ postW)
      w = true ∧
    pre = mosaicStateRoot H preW ∧
    post = mosaicStateRoot H postW ∧
    outs = [0#64, cash, amount] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words ∧
    ∃ names peer, BoundPaymentOpening H Q tx key names terms pre post nonce cash a.toBitVec amount peer

private def mosaicContracts (H : Comp) (Q : Asked) (c : SlabCircuit) (states : Nat)
    (asset : Option UInt64) (payment : Bool := false) :
    BookContracts (mosaicBook c states asset payment)
  | 0, mem, _, _, cs, ret =>
    match asset with
    | none =>
      Accepted H c states (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1)
        ((List.range 3).map (spineWord mem (mem ret).2))
    | some a =>
      if payment then
        PaymentAccepted H Q c states a (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1)
          ((List.range 17).map (spineWord mem (mem ret).2))
      else
        PortAccepted H c states a (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1)
          ((List.range 17).map (spineWord mem (mem ret).2))
  | _, _, _, _, _, _ => True

private theorem entry_region {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (c : SlabCircuit) (states : Nat) (asset : Option UInt64) (payment : Bool := false)
    (hnoShout : c.allShoutReads = [])
    (hlen : 2 * states ≤ c.pubIoWords.length)
    (hport : asset.isSome → 2 * states + boundContextWords ≤ c.pubIoWords.length) :
    RegionSatisfiesContract (mosaicBook c states asset payment) sponge
      (mosaicContracts H Q c states asset payment)
      (SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have htrm : DW.v V (dwAt 6) = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ (entry c states asset payment)
    (fun r _ _ => mosaicContracts H Q c states asset payment 0 mem a0 a1 cs (V r.id))
  unfold entry
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n1 _ l1 ⟨hn1, hzero, _, hzv⟩
  refine (SemBWP.of_semWP (wp_constW (mosaicTerms c).a)).step ?_
  intro t0 n2 _ l2 ⟨hn2, ht0, _, ht0v⟩
  refine (SemBWP.of_semWP (wp_constW (mosaicTerms c).b)).step ?_
  intro t1 n3 _ l3 ⟨hn3, ht1, _, ht1v⟩
  refine (SemBWP.of_semWP (wp_constW (mosaicTerms c).c)).step ?_
  intro t2 n4 _ l4 ⟨hn4, ht2, _, ht2v⟩
  refine (SemBWP.of_semWP (wp_constW (mosaicTerms c).d)).step ?_
  intro t3 n5 _ l5 ⟨hn5, ht3, _, ht3v⟩
  have hdw6 : DW.Lt (dwAt 6) n5 :=
    ⟨show 6 < n5 by omega, show 7 < n5 by omega, show 8 < n5 by omega, show 9 < n5 by omega⟩
  have hdwT : DW.Lt ⟨t0, t1, t2, t3⟩ n5 :=
    ⟨show t0.id < n5 by omega, show t1.id < n5 by omega, show t2.id < n5 by omega, ht3⟩
  refine (sameD_bwp hdw6 hdwT).step ?_
  intro _ n6 _ l6 ⟨hn6, htermsEq⟩
  have hterms : dgAt cs 4 = mosaicTerms c := by
    rw [← htrm, htermsEq rfl]
    exact Dg.ext ht0v ht1v ht2v ht3v
  refine (readWordsGo_bwp (List.range ((c.numWords + 1) / 2)) #[] (by simp)).step ?_
  intro values n7 _ l7 ⟨hn7, hvals⟩
  let w : Nat → Wire := fun i => values[i]?.getD zero
  have hzero7 : zero.id < n7 := by omega
  have hw7 : ∀ i, (w i).id < n7 := by
    intro i
    show (values[i]?.getD zero).id < n7
    by_cases h : i < values.size
    · rw [Array.getElem?_eq_getElem h, Option.getD_some]
      exact hvals _ (Array.getElem_mem h)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
      exact hzero7
  refine (checkRows_bwp c hw7).step ?_
  intro _ n8 _ l8 ⟨hn8, hand, hmul⟩
  let start := c.pubIoWords.length - 2 * states
  let both := (c.pubIoWords.drop start).map w
  have hboth8 : ∀ x ∈ both, x.id < n8 := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hx
    exact Nat.lt_of_lt_of_le (hw7 idx) l8
  have htake8 : ∀ x ∈ both.take states, x.id < n8 := fun x hx => hboth8 x (List.mem_of_mem_take hx)
  have hdrop8 : ∀ x ∈ both.drop states, x.id < n8 := fun x hx => hboth8 x (List.mem_of_mem_drop hx)
  refine (commit_bwp hs htake8 (Nat.lt_of_lt_of_le hzero7 l8) hzv).step ?_
  intro preD n9 _ l9 ⟨hn9, hpreLt, hpreV⟩
  have hdw2 : DW.Lt (dwAt 2) n9 :=
    ⟨show 2 < n9 by omega, show 3 < n9 by omega, show 4 < n9 by omega, show 5 < n9 by omega⟩
  refine (sameD_bwp hdw2 hpreLt).step ?_
  intro _ n10 _ l10 ⟨hn10, hpreEq⟩
  have hpreRoot : dgAt cs 0 = mosaicStateRoot H ((both.take states).map fun x => V x.id) := by
    rw [← hpre, hpreEq rfl, hpreV]
  have hdrop10 : ∀ x ∈ both.drop states, x.id < n10 := fun x hx =>
    Nat.lt_of_lt_of_le (hdrop8 x hx) (by omega)
  refine (commit_bwp hs hdrop10 (by omega) hzv).step ?_
  intro postD n11 _ l11 ⟨hn11, hpostLt, hpostV⟩
  let val : Nat → Word := fun i => V (w i).id
  have hsat : MosaicVkRegistry.checkBaseSat c (c.pubIoWords.map val) val = true := by
    unfold MosaicVkRegistry.checkBaseSat
    simp [val, hand, hmul, hnoShout]
  have hpreMap : (both.take states).map (fun x => V x.id) = ((c.pubIoWords.map val).drop start).take states := by
    rw [List.map_take, List.map_map, ← List.map_drop]; rfl
  have hpostMap : (both.drop states).map (fun x => V x.id) = ((c.pubIoWords.map val).drop start).drop states := by
    simp only [both, List.map_drop, List.map_map]; rfl
  cases asset with
  | none =>
    have houts11 : ∀ x ∈ ([zero, zero, zero] : List Wire), x.id < n11 := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    refine (packOuts_bwp hpostLt houts11 (by omega)).weaken ?_
    intro ret _ _ _ ⟨_, _, hrec, hsp⟩
    dsimp only [mosaicContracts]
    refine ⟨hterms, ?_⟩
    obtain ⟨ha, hp, hq, heq⟩ := split_state_only (c.pubIoWords.map val) states (by simpa using hlen)
    have hstart : (c.pubIoWords.map val).length - 2 * states = start := by simp [start]
    simp only [hstart] at ha hp hq heq
    refine ⟨(c.pubIoWords.map val).take start,
            ((c.pubIoWords.map val).drop start).take states,
            ((c.pubIoWords.map val).drop start).drop states,
            val, ha, hp, hq, by rw [heq]; exact hsat, ?_, ?_, ?_⟩
    · rw [hpreRoot, hpreMap]
    · rw [hrec, hpostV, hpostMap]
    · simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
      rw [hsp 0 (by simp), hsp 1 (by simp), hsp 2 (by simp)]
      simp [hzv]
  | some a =>
    have hport' : 2 * states + 16 ≤ c.pubIoWords.length := by
      have := hport rfl; simpa [boundContextWords] using this
    let pub : Nat → Wire := fun off => w (c.pubIoWords.getD (start - boundContextWords + off) 0)
    have hpub11 : ∀ off, (pub off).id < n11 := fun off =>
      Nat.lt_of_lt_of_le (hw7 (c.pubIoWords.getD (start - boundContextWords + off) 0)) (by omega)
    refine (smallM_bwp (hpub11 14)).step ?_
    intro _ n12 _ l12 ⟨hn12, hsmall0⟩
    refine (smallM_bwp (Nat.lt_of_lt_of_le (hpub11 15) l12)).step ?_
    intro _ n13 _ l13 ⟨hn13, hsmall1⟩
    let outWires : List Wire :=
      [zero, pub 14, pub 15,
       pub 0, pub 1, pub 2, pub 3,
       pub 4, pub 5,
       pub 6, pub 7, pub 8, pub 9,
       pub 10, pub 11, pub 12, pub 13]
    have finishPort : ∀ {n14 : Nat} {es14 : ESt}, n13 ≤ n14 → (a = 0 → V (pub 15).id = 0#64) →
        SemBWP mem sponge (ContractCallOk (mosaicContracts H Q c states (some a) payment) mem) V ⟨2 + 8⟩ true n14 es14
          (do if payment then checkPayment c.numWords pub a postD zero
              packOuts postD outWires zero)
          (fun r _ _ => mosaicContracts H Q c states (some a) payment 0 mem a0 a1 cs (V r.id)) := by
      intro n14 es14 hn14 hnative
      have finishPack : ∀ {n15 : Nat} {es15 : ESt}, n14 ≤ n15 →
          (payment = true → ∃ names peer, BoundPaymentOpening H Q
            ⟨V (pub 0).id, V (pub 1).id, V (pub 2).id, V (pub 3).id⟩
            ⟨V (pub 6).id, V (pub 7).id, V (pub 8).id, V (pub 9).id⟩
            names (DW.v V (dwAt 6)) (DW.v V (dwAt 2)) (postD.v V)
            (V (pub 4).id) (V (pub 14).id) a.toBitVec (V (pub 15).id) peer) →
          SemBWP mem sponge (ContractCallOk (mosaicContracts H Q c states (some a) payment) mem) V ⟨2 + 8⟩ true n15 es15
            (packOuts postD outWires zero)
            (fun r _ _ => mosaicContracts H Q c states (some a) payment 0 mem a0 a1 cs (V r.id)) := by
        intro n15 es15 hn15 hopen
        have houts15 : ∀ x ∈ outWires, x.id < n15 := by
          intro x hx
          simp only [outWires, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          all_goals exact Nat.lt_of_lt_of_le (hpub11 _) (by omega)
        refine (packOuts_bwp (hpostLt.mono (by omega)) houts15 (by omega)).weaken ?_
        intro ret _ _ _ ⟨_, _, hrec, hsp⟩
        dsimp only [mosaicContracts]
        let allPub := c.pubIoWords.map val
        let argLen := start - boundContextWords
        have hargLen : argLen + 16 = start := by
          simp only [argLen, start, boundContextWords]; omega
        have h16le : argLen + 16 ≤ allPub.length := by
          simp only [allPub, List.length_map, hargLen, start]; omega
        let tx : Dg := ⟨V (pub 0).id, V (pub 1).id, V (pub 2).id, V (pub 3).id⟩
        let nonce : Word := V (pub 4).id
        let slot : Word := V (pub 5).id
        let key : Dg := ⟨V (pub 6).id, V (pub 7).id, V (pub 8).id, V (pub 9).id⟩
        let inst : Dg := ⟨V (pub 10).id, V (pub 11).id, V (pub 12).id, V (pub 13).id⟩
        let cash : Word := V (pub 14).id
        let amount : Word := V (pub 15).id
        have hctx : (allPub.drop argLen).take 16 =
            tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount] := by
          have ht := take_16_eq allPub argLen h16le
          have hg : ∀ off, off < 16 → allPub.getD (argLen + off) default = V (pub off).id := by
            intro off hoff
            show allPub.getD (argLen + off) 0#64 = val (c.pubIoWords.getD (argLen + off) 0)
            exact getD_map_val c.pubIoWords (argLen + off) (by simp only [allPub, List.length_map] at h16le; omega)
          rw [ht]
          simp only [Dg.words, List.cons_append, List.nil_append, tx, nonce, slot, key, inst, cash, amount]
          rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
              hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide),
              hg 8 (by decide), hg 9 (by decide), hg 10 (by decide), hg 11 (by decide),
              hg 12 (by decide), hg 13 (by decide), hg 14 (by decide), hg 15 (by decide)]
        have hsplit : (allPub.take argLen ++ (tx.words ++ [nonce, slot] ++ key.words ++ inst.words ++ [cash, amount])) ++
            ((allPub.drop start).take states) ++ ((allPub.drop start).drop states) = allPub := by
          rw [← hctx]
          have htakeAdd : allPub.take argLen ++ (allPub.drop argLen).take 16 = allPub.take start := by
            rw [← hargLen]
            have : allPub.take (argLen + 16) = allPub.take argLen ++ (allPub.drop argLen).take 16 := by
              rw [← List.take_append_drop argLen (allPub.take (argLen + 16))]
              rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              congr 2; omega
            exact this.symm
          rw [htakeAdd, List.append_assoc, List.take_append_drop, List.take_append_drop]
        have houtsEq : (List.range 17).map (spineWord mem (mem (V ret.id)).2) =
            [0#64, cash, amount] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words := by
          have hlenOut : outWires.length = 17 := rfl
          simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
            Dg.words, List.cons_append, List.nil_append]
          rw [hsp 0 (by rw [hlenOut]; decide), hsp 1 (by rw [hlenOut]; decide), hsp 2 (by rw [hlenOut]; decide),
              hsp 3 (by rw [hlenOut]; decide), hsp 4 (by rw [hlenOut]; decide), hsp 5 (by rw [hlenOut]; decide),
              hsp 6 (by rw [hlenOut]; decide), hsp 7 (by rw [hlenOut]; decide), hsp 8 (by rw [hlenOut]; decide),
              hsp 9 (by rw [hlenOut]; decide), hsp 10 (by rw [hlenOut]; decide), hsp 11 (by rw [hlenOut]; decide),
              hsp 12 (by rw [hlenOut]; decide), hsp 13 (by rw [hlenOut]; decide), hsp 14 (by rw [hlenOut]; decide),
              hsp 15 (by rw [hlenOut]; decide), hsp 16 (by rw [hlenOut]; decide)]
          simp [outWires, hzv, tx, nonce, slot, key, inst, cash, amount]
        cases payment with
        | false =>
          exact ⟨hterms, allPub.take argLen, (allPub.drop start).take states, (allPub.drop start).drop states,
            tx, key, inst, nonce, slot, cash, amount, val,
            by simp [allPub, argLen, start, boundContextWords]; omega,
            by simp [allPub, start]; omega,
            by simp [allPub, start]; omega,
            hsmall0 rfl, hsmall1 rfl, hnative,
            by rw [hsplit]; exact hsat,
            by rw [hpreRoot, hpreMap],
            by rw [hrec, hpostV, hpostMap], houtsEq⟩
        | true =>
          obtain ⟨names, peer, hpo⟩ := hopen rfl
          rw [hpre, htrm, ← hrec] at hpo
          exact ⟨hterms, allPub.take argLen, (allPub.drop start).take states, (allPub.drop start).drop states,
            tx, key, inst, nonce, slot, cash, amount, val,
            by simp [allPub, argLen, start, boundContextWords]; omega,
            by simp [allPub, start]; omega,
            by simp [allPub, start]; omega,
            hsmall0 rfl, hsmall1 rfl, hnative,
            by rw [hsplit]; exact hsat,
            by rw [hpreRoot, hpreMap],
            by rw [hrec, hpostV, hpostMap], houtsEq, ⟨names, peer, hpo⟩⟩
      cases payment with
      | false =>
        exact finishPack (Nat.le_refl _) (fun h => by cases h)
      | true =>
        refine (checkPayment_bwp hs a (fun off => Nat.lt_of_lt_of_le (hpub11 off) (by omega))
          ⟨show 2 < n14 by omega, show 3 < n14 by omega, show 4 < n14 by omega, show 5 < n14 by omega⟩
          ⟨show 6 < n14 by omega, show 7 < n14 by omega, show 8 < n14 by omega, show 9 < n14 by omega⟩
          (hpostLt.mono (by omega)) (by omega) hzv).step ?_
        intro _ n15 _ _ ⟨hn15, hpo⟩
        exact finishPack hn15 (fun _ => hpo)
    dsimp only
    by_cases ha0 : a = 0
    · have hb : (a == 0) = true := beq_iff_eq.2 ha0
      simp only [hb, ↓reduceIte]
      refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (hpub11 15) (by omega)) (by omega))).step ?_
      intro _ n14 _ l14 ⟨hn14, _, heq⟩
      exact finishPort (Nat.le_of_lt hn14) (fun _ => (heq rfl).trans hzv)
    · have hb : (a == 0) = false := beq_false_of_ne ha0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact finishPort (Nat.le_refl _) (fun h => absurd h ha0)

private theorem mosaicBook_regions {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (c : SlabCircuit) (states : Nat) (asset : Option UInt64) (payment : Bool := false)
    (hnoShout : c.allShoutReads = [])
    (hlen : 2 * states ≤ c.pubIoWords.length)
    (hport : asset.isSome → 2 * states + boundContextWords ≤ c.pubIoWords.length) :
    ∀ src ∈ (mosaicBook c states asset payment).srcs,
      RegionSatisfiesContract (mosaicBook c states asset payment) sponge
        (mosaicContracts H Q c states asset payment) src := by
  intro src hm
  simp only [mosaicBook, List.mem_singleton] at hm
  subst hm
  exact entry_region hs c states asset payment hnoShout hlen hport

/-- **State-only Surface leg book soundness (`--mosaic-leg`, `StateAbi ⟨4, 3⟩`).**
An accepted run of `mosaicBook c states none` produces a satisfying witness for `c` on
`args ++ pre ++ post`, binds the `SSQMOSVK1` terms, commits `pre` and `post`, and fixes all
three outputs (including both gains) to zero. -/
theorem mosaicBook_sound {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (c : SlabCircuit) (states : Nat)
    (hnoShout : c.allShoutReads = []) (hlen : 2 * states ≤ c.pubIoWords.length)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c states none).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi none) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi none) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi none) obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Accepted H c states
      (dgAt (entryPreRoots.map we) 0)
      (dgAt ((stateEntryArgs (mosaicAbi none) obl).map we) 0)
      (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts (mosaicAbi none) obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract (mosaicBook c states none) (mosaicAbi none) 0 obl
    (mosaicBook_anchors_ok c states none) sponge (mosaicContracts H Q c states none)
    (mosaicBook_regions hs c states none false hnoShout hlen (by simp))
    mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg).1 hOk
  dsimp only [mosaicContracts] at hC
  obtain ⟨hterms, args, preW, postW, w, ha, hp, hq, hsat, hpre, hpost, houts⟩ := hC
  refine ⟨hterms, args, preW, postW, w, ha, hp, hq, hsat, hpre, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact hpost
  · rw [← houts]
    simp only [stateEntryOuts, mosaicAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-- **Bound custody-port Surface leg book soundness (`--mosaic-port-leg` and `--mosaic-payment-leg`, `StateAbi ⟨4, 17⟩`).**
An accepted run of `mosaicBook c states (some a) payment` produces a satisfying witness for `c` on
`args ++ boundContext ++ pre ++ post`, proves `Small` on both signed gains and `amount = 0`
when `a = 0`, binds `SSQMOSVK1`, commits `pre` and `post`, and outputs all 17 words checked
by Closing lane 18 (`boundProg`). -/
theorem mosaicPortBook_sound {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (c : SlabCircuit) (states : Nat) (a : UInt64) (payment : Bool := false)
    (hnoShout : c.allShoutReads = []) (hport : 2 * states + boundContextWords ≤ c.pubIoWords.length)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c states (some a) payment).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map l.2 = [(mem (l.2 addr)).1, (mem (l.2 addr)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi (some a)) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi (some a)) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi (some a)) obl, (we p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map we = [(mem (we addr)).1, (mem (we addr)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    PortAccepted H c states a
      (dgAt (entryPreRoots.map we) 0)
      (dgAt ((stateEntryArgs (mosaicAbi (some a)) obl).map we) 0)
      (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts (mosaicAbi (some a)) obl).map we) := by
  have hlen : 2 * states ≤ c.pubIoWords.length := by omega
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract (mosaicBook c states (some a) payment)
    (mosaicAbi (some a)) 0 obl (mosaicBook_anchors_ok c states (some a) payment)
    sponge (mosaicContracts H Q c states (some a) payment)
    (mosaicBook_regions hs c states (some a) payment hnoShout hlen (fun _ => hport))
    mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg).1 hOk
  have hPort : PortAccepted H c states a (dgAt (entryPreRoots.map we) 0)
      (dgAt ((stateEntryArgs (mosaicAbi (some a)) obl).map we) 0)
      (recAt mem (mem (we entryWRet0)).1)
      ((List.range 17).map (spineWord mem (mem (we entryWRet0)).2)) := by
    cases payment with
    | false => exact hC
    | true =>
      obtain ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
        ha, hp, hq, hs0, hs1, hnat, hsat, hpre, hpost, houts, _⟩ := hC
      exact ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
        ha, hp, hq, hs0, hs1, hnat, hsat, hpre, hpost, houts⟩
  obtain ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
    ha, hp, hq, hs0, hs1, hnat, hsat, hpre, hpost, houts⟩ := hPort
  refine ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
    ha, hp, hq, hs0, hs1, hnat, hsat, hpre, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact hpost
  · rw [← houts]
    simp only [stateEntryOuts, mosaicAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-- **Signed payment Surface leg book soundness (`--mosaic-payment-leg`, `StateAbi ⟨4, 17⟩`).**
An accepted run of `mosaicBook c states (some a) true` establishes both `PortAccepted` and
that the transaction opens to the signed payment salt (`PaymentOpening`). -/
theorem mosaicPaymentBook_sound {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    (c : SlabCircuit) (states : Nat) (a : UInt64)
    (hnoShout : c.allShoutReads = []) (hport : 2 * states + boundContextWords ≤ c.pubIoWords.length)
    (obl : Bool) (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ (mosaicBook c states (some a) true).srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map l.2 = [(mem (l.2 addr)).1, (mem (l.2 addr)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit (mosaicAbi (some a)) obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord (mosaicAbi (some a)) obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts (mosaicAbi (some a)) obl, (we p.en).getLsbD 0 = true →
      ∃ addr, p.addr = some addr ∧ p.vals.map we = [(mem (we addr)).1, (mem (we addr)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    PaymentAccepted H Q c states a
      (dgAt (entryPreRoots.map we) 0)
      (dgAt ((stateEntryArgs (mosaicAbi (some a)) obl).map we) 0)
      (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts (mosaicAbi (some a)) obl).map we) := by
  have hlen : 2 * states ≤ c.pubIoWords.length := by omega
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract (mosaicBook c states (some a) true)
    (mosaicAbi (some a)) 0 obl (mosaicBook_anchors_ok c states (some a) true)
    sponge (mosaicContracts H Q c states (some a) true)
    (mosaicBook_regions hs c states (some a) true hnoShout hlen (fun _ => hport))
    mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot hEntryArena hEntryReg).1 hOk
  dsimp only [mosaicContracts, ↓reduceIte] at hC
  obtain ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
    ha, hp, hq, hs0, hs1, hnat, hsat, hpre, hpost, houts, hopen⟩ := hC
  have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
  refine ⟨hterms, args, preW, postW, tx, key, inst, nonce, slot, cash, amount, w,
    ha, hp, hq, hs0, hs1, hnat, hsat, hpre, ?_, ?_, ?_⟩
  · rw [e]; exact hpost
  · rw [← houts]
    simp only [stateEntryOuts, mosaicAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)
  · rw [e]; exact hopen

#assert_std_axioms mosaicBook_anchors_ok mosaicBook_sound mosaicPortBook_sound mosaicPaymentBook_sound

end PanZk.Zkvm.SolanaSquared.MosaicLeg
