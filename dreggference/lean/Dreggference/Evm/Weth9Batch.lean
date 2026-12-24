-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Closed

/-!
# Every successful WETH9 `transfer`, its storage and its gas

`Xfer` is a transfer: sender, recipient, amount. `Xfer.move t S` is the token's storage after it
from storage `S`: the sender's balance slot debited, then the recipient's credited, the credit
reading the debited storage (so a transfer to oneself changes nothing).

`transfer_ran`: for **every** transfer whose sender holds the amount, every frame that runs the
deployed WETH9 bytes on its call data, first thing in its transaction, returns `1`, leaves the
storage `t.move S`, uses exactly `t.gas S` gas and moves the refund counter by `t.refund S`. No case is
left out: the recipient may hold nothing (its slot is set, 20,000 gas), the sender may send all it
holds (its slot is cleared, with the clearing refund), the amount may be zero, and the two may be one
account. `Xfer.gas` and `Xfer.refund` read these cases off the two balances (EIP-2929 access,
EIP-3529 refunds as the block's rules have them, EIP-2200 metering).

`Batch S ts S'`: the transfers `ts`, in order, each its own transaction, take the token's storage from
`S` to `S'`, each sender holding its amount when its turn comes, and each one runs as `transfer_ran`
says on the storage the ones before it left (`Ran`).
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- An `SSTORE` to a warm slot under net metering with the stipend sentry, whatever the slot's
original, current and new values: Jaune's own row prices it. -/
theorem ms_sstore_warm {rules : ForkRules} (hpr : Priced rules)
    (hsen : rules.sstore.stipendSentry = true) (orig : U256 → U256) (env : Env) (hst : env.ctx.isStatic = false)
    (key val : Expr) (r : List Step) (g : Gauge) (k v : U256) (hk : key.eval env = k) (hv : val.eval env = v)
    (hw : g.warm k = true) (h0 : 2301 ≤ g.gas) (c : Nat)
    (hc : (SstoreRow.ofRules rules).gasCost false v (orig k) (g.cur k) = c) (h : c ≤ g.gas) :
    meterSpine rules orig env (.sstore key val :: r) g =
      meterSpine rules orig env r ⟨g.gas - c, fun x => decide (x = k) || g.warm x,
        fun x => if x = k then v else g.cur x,
        (SstoreRow.ofRules rules).refundCounter v (orig k) (g.cur k) g.refund⟩ := by
  have hsentry : (SstoreRow.ofRules rules).sentry false = 2301 := by
    simp [SstoreRow.ofRules, hpr.stateGas, hsen, Gas.callStipend]
  simp only [meterSpine, hst, Bool.false_eq_true, ite_false, Gauge.sstore, hk, hv, hw, Bool.not_true, hc,
    hsentry]
  rw [if_neg (by omega), if_pos h]
  rfl

/-- **The gas of a token transfer's path, for any two keys and any values.** `meter_transfer_pattern`
without its case distinctions: `pB` is the price of the read of the second key after the first is
warm, `C1` and `C2` what Jaune's row charges the two writes, the second on the storage the first left. -/
theorem meter_transfer_any {rules : ForkRules} (hpr : Priced rules) (hsen : rules.sstore.stipendSentry = true)
    (orig : U256 → U256) (env : Env) (hst : env.ctx.isStatic = false) (K1 K2 K3 V3 K4 K5 V5 : Expr)
    (c1 c2 c3 c4 c5 c6 : Nat) (g : Gauge) (kA kB vA vB : U256)
    (h1 : K1.eval env = kA) (h2 : K2.eval env = kA) (h3 : K3.eval env = kA) (hv3 : V3.eval env = vA)
    (h4 : K4.eval env = kB) (h5 : K5.eval env = kB) (hv5 : V5.eval env = vB) (pA pB C1 C2 : Nat)
    (hpA : (if g.warm kA then 100 else 2100) = pA)
    (hpB : (if decide (kB = kA) || g.warm kB then 100 else 2100) = pB)
    (hC1 : (SstoreRow.ofRules rules).gasCost false vA (orig kA) (g.cur kA) = C1)
    (hC2 : (SstoreRow.ofRules rules).gasCost false vB (orig kB) (if kB = kA then vA else g.cur kB) = C2)
    (hgas : c1 + pA + c2 + 100 + c3 + C1 + c4 + pB + c5 + C2 + c6 + 2301 ≤ g.gas) :
    ∃ g', meterSpine rules orig env [.charge c1, .sload K1, .charge c2, .sload K2, .charge c3,
        .sstore K3 V3, .charge c4, .sload K4, .charge c5, .sstore K5 V5, .log, .charge c6] g = some g' ∧
      g'.gas = g.gas - (c1 + pA + c2 + 100 + c3 + C1 + c4 + pB + c5 + C2 + c6) ∧
      g'.refund = (SstoreRow.ofRules rules).refundCounter vB (orig kB) (if kB = kA then vA else g.cur kB)
        ((SstoreRow.ofRules rules).refundCounter vA (orig kA) (g.cur kA) g.refund) := by
  rw [ms_charge _ _ _ _ _ _ (by omega),
    ms_sload _ _ _ K1 _ _ kA h1 pA (by exact hpA) (by show pA ≤ g.gas - c1; omega),
    ms_charge _ _ _ _ _ _ (by show c2 ≤ g.gas - c1 - pA; omega),
    ms_sload _ _ _ K2 _ _ kA h2 100 (by simp) (by show 100 ≤ g.gas - c1 - pA - c2; omega),
    ms_charge _ _ _ _ _ _ (by show c3 ≤ g.gas - c1 - pA - c2 - 100; omega),
    ms_sstore_warm hpr hsen _ _ hst K3 V3 _ _ kA vA h3 hv3 (by simp)
      (by show 2301 ≤ g.gas - c1 - pA - c2 - 100 - c3; omega) C1 (by exact hC1)
      (by show C1 ≤ g.gas - c1 - pA - c2 - 100 - c3; omega),
    ms_charge _ _ _ _ _ _ (by show c4 ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1; omega),
    ms_sload _ _ _ K4 _ _ kB h4 pB (by rw [← hpB]; by_cases hk : kB = kA <;> simp [hk])
      (by show pB ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4; omega),
    ms_charge _ _ _ _ _ _ (by show c5 ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4 - pB; omega),
    ms_sstore_warm hpr hsen _ _ hst K5 V5 _ _ kB vB h5 hv5 (by simp)
      (by show 2301 ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4 - pB - c5; omega) C2 (by exact hC2)
      (by show C2 ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4 - pB - c5; omega)]
  simp only [meterSpine, hst, Bool.false_eq_true, ite_false]
  rw [if_pos (by show c6 ≤ g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4 - pB - c5 - C2; omega)]
  refine ⟨_, rfl, ?_, rfl⟩
  show g.gas - c1 - pA - c2 - 100 - c3 - C1 - c4 - pB - c5 - C2 - c6 = _
  omega

#assert_std_axioms meter_transfer_any

end Dreggference.Evm.Sym

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

/-! ## A transfer -/

/-- A transfer: who sends, who receives, how much. -/
structure Xfer where
  src : Address
  dst : Address
  amt : U256

/-- The sender's balance slot. -/
def Xfer.a (t : Xfer) : U256 := balanceSlot t.src.toU256
/-- The recipient's balance slot. -/
def Xfer.b (t : Xfer) : U256 := balanceSlot t.dst.toU256

/-- The storage after the debit. -/
def Xfer.debit (t : Xfer) (S : U256 → U256) : U256 → U256 := fun x => if x = t.a then S t.a - t.amt else S x

/-- The token's storage after the transfer from storage `S`. -/
def Xfer.move (t : Xfer) (S : U256 → U256) : U256 → U256 :=
  fun x => if x = t.b then t.debit S t.b + t.amt else t.debit S x

/-- What an `SSTORE` of `v` costs at a warm slot that held `c` at the transaction's start and still
does: nothing changes, a zero word is set, a nonzero one is changed. -/
def storeGas (v c : U256) : Nat := if v = c then 100 else if c = 0 then 20000 else 2900

/-- The refund of clearing such a slot. -/
def clearRefund (rules : ForkRules) (v c : U256) : Int :=
  if v ≠ c ∧ v = 0 then rules.gas.sstoreClearsSchedule else 0

/-- The gas a transfer uses, from the storage it starts on, both slots cold. A transfer to oneself
reads its slot cold once and restores it. -/
def Xfer.gas (t : Xfer) (S : U256 → U256) : Nat :=
  if t.b = t.a then 5162 + storeGas (S t.a - t.amt) (S t.a)
  else 7062 + storeGas (S t.a - t.amt) (S t.a) + storeGas (S t.b + t.amt) (S t.b)

/-- What a transfer adds to the refund counter. -/
def Xfer.refund (rules : ForkRules) (t : Xfer) (S : U256 → U256) : Int :=
  if t.b = t.a then (if t.amt = 0 then 0 else 2800)
  else clearRefund rules (S t.a - t.amt) (S t.a) + clearRefund rules (S t.b + t.amt) (S t.b)

/-- **A transfer runs from storage `S`**: every frame running the deployed WETH9 bytes on this
transfer's call data, first thing in its transaction (the token's storage as when it started, no slot
warm), under priced rules with net-metered `SSTORE` and the stipend sentry, not static, no value sent,
with at least `t.gas S` gas and the 2,301 the last write's sentry asks for, returns the word `1` with
the token's storage `t.move S`, exactly `t.gas S` less gas, and `t.refund S` more on its refund
counter. -/
def Ran (t : Xfer) (S : U256 → U256) : Prop :=
  ∀ ctx : CallContext, ctx.code = code → ctx.value = 0 → ctx.caller = t.src → ∀ args : Bytes, args.length = 64 →
    ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args → dstOf ctx = t.dst.toU256 → wadOf ctx = t.amt →
  Priced ctx.block.rules → ctx.block.rules.sstore.netMetering = true →
    ctx.block.rules.sstore.stipendSentry = true → ctx.isStatic = false →
  ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
    storeOf ctx s = S → origOf ctx s = S → (∀ k, (gaugeOf ctx s).warm k = false) →
    t.gas S + 2301 ≤ s.machine.gasLeft →
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
      storeOf ctx e' = t.move S ∧ e'.machine.gasLeft = s.machine.gasLeft - t.gas S ∧
      e'.substate.refund = s.substate.refund + t.refund ctx.block.rules S

/-! ## Jaune's `SSTORE` row at the values a transfer writes -/

section
variable {rules : ForkRules} (hpr : Priced rules) (hnet : rules.sstore.netMetering = true)
include hpr hnet

theorem row_cost (v o c : U256) : (SstoreRow.ofRules rules).gasCost false v o c =
    if o = c ∧ c ≠ v then (if o = 0 then 20000 else 2900) else 100 := by
  simp only [SstoreRow.ofRules, hpr.stateGas, hpr.access, sstoreRegimeGasCost, hnet, ite_true,
    Bool.false_eq_true, ite_false, Nat.zero_add, Gas.sstoreSetGas, Gas.sstoreResetGas, Gas.coldSloadCost,
    Gas.warmStorageReadCost]

theorem row_refund (v o c : U256) (r : Int) : (SstoreRow.ofRules rules).refundCounter v o c r =
    sstoreNewRefundCounter rules.gas v o c r := by
  simp only [SstoreRow.ofRules, hpr.stateGas, hpr.access, hnet]

theorem row_cost_fresh (v c : U256) : (SstoreRow.ofRules rules).gasCost false v c c = storeGas v c := by
  rw [row_cost hpr hnet, storeGas]
  by_cases h : v = c
  · simp [h]
  · simp [h, Ne.symm h]

theorem row_refund_fresh (v c : U256) (r : Int) :
    (SstoreRow.ofRules rules).refundCounter v c c r = r + clearRefund rules v c := by
  rw [row_refund hpr hnet, sstoreNewRefundCounter, clearRefund]
  by_cases h : v = c
  · simp [h]
  · by_cases hv : v = 0
    · subst hv
      have hc : c ≠ 0 := Ne.symm h
      simp [h, hc]
    · have hcv : ¬ c = v := Ne.symm h
      have hv' : ¬ (0 : U256) = v := Ne.symm hv
      by_cases hc : c = 0
      · subst hc; simp [hv, hv']
      · simp [h, hcv, hv, hc]

/-- Writing a slot back to what it held at the start. -/
theorem row_restore (d c : U256) :
    (SstoreRow.ofRules rules).gasCost false c c d = 100 ∧
      ∀ r, (SstoreRow.ofRules rules).refundCounter c c d
        ((SstoreRow.ofRules rules).refundCounter d c c r) =
          r + if d = c then 0 else if c = 0 then 19900 else 2800 := by
  refine ⟨?_, fun r => ?_⟩
  · rw [row_cost hpr hnet]
    by_cases h : c = d <;> simp [h]
  · rw [row_refund_fresh hpr hnet, row_refund hpr hnet, sstoreNewRefundCounter, clearRefund]
    by_cases h : d = c
    · simp [h]
    · by_cases hc : c = 0
      · subst hc
        simp [h, Gas.sstoreSetGas, Gas.warmStorageReadCost]
      · by_cases hd : d = 0
        · subst hd
          simp [h, hc, Gas.sstoreResetGas, Gas.coldSloadCost, Gas.warmStorageReadCost]
        · simp [h, hc, hd, Gas.sstoreResetGas, Gas.coldSloadCost, Gas.warmStorageReadCost]
end

theorem sub_eq_self_iff {x y : U256} (h : y.toNat ≤ x.toNat) : x - y = x ↔ y = 0 := by
  have hs := U256.toNat_sub_eq_of_le x y (U256.le_iff_toNat_le_toNat.mpr h)
  constructor
  · intro he
    rw [he] at hs
    exact U256.toNat_inj _ _ (by rw [U256.toNat_zero]; omega)
  · rintro rfl
    exact U256.toNat_inj _ _ (by rw [hs, U256.toNat_zero]; omega)

/-- The two writes of a transfer on storage `S`, priced: the read of the recipient's slot, the two
writes (the second on the debited storage), their sum with the path's charges, and the refund. -/
theorem writes_price {rules : ForkRules} (hpr : Priced rules) (hnet : rules.sstore.netMetering = true)
    (t : Xfer) (S : U256 → U256) (hf : t.amt.toNat ≤ (S t.a).toNat) (r : Int) :
    ∃ pB C1 C2 : Nat, (if decide (t.b = t.a) || false then 100 else 2100) = pB ∧
      (SstoreRow.ofRules rules).gasCost false (S t.a - t.amt) (S t.a) (S t.a) = C1 ∧
      (SstoreRow.ofRules rules).gasCost false (t.debit S t.b + t.amt) (S t.b)
        (if t.b = t.a then S t.a - t.amt else S t.b) = C2 ∧
      484 + 2100 + 191 + 100 + 16 + C1 + 107 + pB + 16 + C2 + 1948 = t.gas S ∧
      (SstoreRow.ofRules rules).refundCounter (t.debit S t.b + t.amt) (S t.b)
        (if t.b = t.a then S t.a - t.amt else S t.b)
        ((SstoreRow.ofRules rules).refundCounter (S t.a - t.amt) (S t.a) (S t.a) r) = r + t.refund rules S := by
  by_cases hab : t.b = t.a
  · have hd : t.debit S t.b + t.amt = S t.a := by
      rw [hab, Xfer.debit, if_pos rfl, U256.sub_add_cancel]
    obtain ⟨h1, h2⟩ := row_restore hpr hnet (S t.a - t.amt) (S t.a)
    rw [hd]
    simp only [hab, ite_true, decide_true, Bool.true_or]
    refine ⟨100, _, 100, rfl, rfl, h1, ?_, ?_⟩
    · rw [row_cost_fresh hpr hnet, Xfer.gas, if_pos hab]; omega
    · rw [h2 r, Xfer.refund, if_pos hab]
      congr 1
      by_cases h0 : t.amt = 0
      · rw [if_pos ((sub_eq_self_iff hf).2 h0), if_pos h0]
      · rw [if_neg fun e => h0 ((sub_eq_self_iff hf).1 e), if_neg h0, if_neg]
        intro hz
        rw [hz, U256.toNat_zero] at hf
        exact h0 (U256.toNat_inj _ _ (by rw [U256.toNat_zero]; omega))
  · have hd : t.debit S t.b = S t.b := by rw [Xfer.debit, if_neg hab]
    rw [hd]
    simp only [hab, ite_false, decide_false, Bool.false_or, Bool.false_eq_true]
    refine ⟨2100, _, _, rfl, rfl, rfl, ?_, ?_⟩
    · rw [row_cost_fresh hpr hnet, row_cost_fresh hpr hnet, Xfer.gas, if_neg hab]; omega
    · rw [row_refund_fresh hpr hnet, row_refund_fresh hpr hnet, Xfer.refund, if_neg hab, Int.add_assoc]

/-- The path's keys and written values at a transfer's call. -/
theorem xfer_evals (t : Xfer) (ctx : CallContext) (S : U256 → U256) (hsrc : ctx.caller = t.src)
    (hdst : dstOf ctx = t.dst.toU256) (hwad : wadOf ctx = t.amt) :
    kSender.eval { ctx, store := S } = t.a ∧ kRecipient.eval { ctx, store := S } = t.b ∧
      vDebit.eval { ctx, store := S } = S t.a - t.amt ∧ vCredit.eval { ctx, store := S } = t.debit S t.b + t.amt ∧
      transferStore ctx S = t.move S := by
  have ha : balanceSlot ctx.caller.toU256 = t.a := by rw [hsrc]; rfl
  have hb : balanceSlot (dstOf ctx) = t.b := by rw [hdst]; rfl
  have hkA := kSender_eval ctx S
  have hkB := kRecipient_eval ctx S
  have hw : Bytes.toU256 (ctx.calldata.sliceD 36 32 0) = t.amt := hwad
  refine ⟨hkA.trans ha, hkB.trans hb, ?_, ?_, ?_⟩
  · simp only [vDebit, Expr.eval, Store.eval, Op2.fn, hkA, ha, toU256_zero_toNat, Nat.zero_add, hw]
  · simp only [vCredit, vDebit, Expr.eval, Store.eval, Op2.fn, hkA, hkB, ha, hb, toU256_zero_toNat, Nat.zero_add, hw,
      Xfer.debit]
  · unfold transferStore Xfer.move Xfer.debit
    rw [ha, hb, hwad]

private theorem ret_word (env : Env) (e : Frame.State) :
    Ending.ret.res (((Data.cons (.lit 1) .nil).bytes env).take 32) e =
      .finished (Nat.toU256 1).toBytes e := by
  simp only [Ending.res, Data.bytes, Expr.eval, List.append_nil]
  rw [List.take_of_length_le (by rw [U256.length_toBytes])]

set_option maxRecDepth 100000 in
/-- **Every transfer its sender can pay runs.** The one hypothesis is that the sender's balance slot
holds the amount. -/
theorem transfer_ran (t : Xfer) (S : U256 → U256) (hf : t.amt.toNat ≤ (S t.a).toNat) : Ran t S := by
  intro ctx hcode hv hsrc args hargs hcd hdst hwad hpr hnet hsen hstat s hs hm hS hO hcold hgas
  subst hS
  obtain ⟨hkA, hkB, hvA, hvB, hmove⟩ := xfer_evals t ctx (storeOf ctx s) hsrc hdst hwad
  have ha : balanceSlot ctx.caller.toU256 = t.a := by rw [hsrc]; rfl
  obtain ⟨hp, hwr, hld, _, _⟩ := transferRel_paths
  obtain ⟨_, _, _, _, hleaf⟩ := transferSpec_shape
  have hsp := transferPath_spine
  rw [hld, hwr] at hsp
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hsp
  have hc : CondsHold { ctx, store := storeOf ctx s } transferPath.1 := by
    rw [hp]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [cValue_eval]; exact decide_eq_true hv
    · rw [cFunds_eval, ha, hwad]; exact decide_eq_true hf
  have hr := (transfer_rel ctx hcode args hargs hcd s hs hm).trans
    (walk_run _ transferRel transferDirs transferPath.1 transferPath.2
      (transfer_walk.trans (congrArg some (Prod.eta _).symm)) hc (strip s))
  obtain ⟨pB, C1, C2, hpB, hC1, hC2, hsum, hR⟩ :=
    writes_price hpr hnet t (storeOf ctx s) hf (gaugeOf ctx s).refund
  have hO' : origOf ctx (strip s) = storeOf ctx s := hO
  have hgas' : 484 + 2100 + 191 + 100 + 16 + C1 + 107 + pB + 16 + C2 + 1948 + 2301 ≤ (gaugeOf ctx s).gas := by
    rw [hsum]; exact hgas
  obtain ⟨g', hmeter, hgg, hgr⟩ := meter_transfer_any hpr hsen (storeOf ctx s)
    { ctx, store := storeOf ctx s } hstat kSender kSender kSender vDebit kRecipient kRecipient vCredit
    484 191 16 107 16 1948 (gaugeOf ctx s) t.a t.b _ _ hkA hkA hkA hvA hkB hkB hvB 2100 pB C1 C2
    (by rw [hcold, if_neg Bool.false_ne_true]) (by rw [hcold]; exact hpB) hC1 hC2 hgas'
  rw [hsum] at hgg
  have hlf : transferPath.2.leaf.isSome = true := by rw [hleaf]; rfl
  have hm' : transferPath.2.meter ctx.block.rules (origOf ctx (strip s)) { ctx, store := storeOf ctx s }
      (gaugeOf ctx (strip s)) = some g' := by
    rw [meter_spine _ _ _ transferPath.2 hlf, hsp, hO']; exact hmeter
  obtain ⟨e', hrun, hge, hst⟩ :=
    run_linear_metered { ctx, store := storeOf ctx s } hpr hstat transferPath.2 hleaf (strip s) hm'
  refine ⟨e', (hr.trans hrun).trans (ret_word _ e'), ?_, ?_, ?_⟩
  · rw [hst, ← hmove]
    exact transfer_writes ctx (storeOf ctx s)
  · show (gaugeOf ctx e').gas = _
    rw [hge, hgg]
    rfl
  · show (gaugeOf ctx e').refund = _
    rw [hge]
    exact hgr.trans hR

#assert_std_axioms transfer_ran

/-! ## Transfers in order -/

/-- The transfers `ts`, in order, each its own transaction, take the token's storage from `S` to
`S'`: each sender holds its amount when its turn comes, and each transfer runs on the storage the
ones before it left. -/
inductive Batch : (U256 → U256) → List Xfer → (U256 → U256) → Prop
  | nil (S : U256 → U256) : Batch S [] S
  | cons {S S' : U256 → U256} {t : Xfer} {ts : List Xfer} :
      t.amt.toNat ≤ (S t.a).toNat → Ran t S → Batch (t.move S) ts S' → Batch S (t :: ts) S'

/-- The storage after a batch is a function of the storage before. -/
theorem Batch.unique {S S' S'' : U256 → U256} {ts : List Xfer} (h : Batch S ts S') (h' : Batch S ts S'') :
    S' = S'' := by
  induction h with
  | nil => cases h'; rfl
  | cons _ _ _ ih => cases h' with | cons _ _ h => exact ih h

/-- Batches whose storages meet are one batch. -/
theorem Batch.append {S S' S'' : U256 → U256} {ts us : List Xfer} (h : Batch S ts S') (h' : Batch S' us S'') :
    Batch S (ts ++ us) S'' := by
  induction h with
  | nil => exact h'
  | cons hf hr _ ih => exact .cons hf hr (ih h')

#assert_std_axioms Batch.unique Batch.append

end Dreggference.Evm.Weth9
