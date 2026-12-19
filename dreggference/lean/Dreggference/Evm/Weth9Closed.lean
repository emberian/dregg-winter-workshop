-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Gas

/-!
# WETH9's `transfer` in closed form

From `transfer_rel` (the deployed bytes' run is `transferRel`), along the three paths of the
relation (`Tree.walk`, `walk_run`, `run_linear`), for every call of the deployed code on
`transfer(dst, wad)` call data at its first instruction:

* `transfer_success`: when no value is sent and the caller's balance slot
  `balanceSlot caller = keccak(caller ‖ 3)` holds at least `wad`, the frame halts exceptionally
  (out of gas, or the write in a static call) or returns the word `1` with the token's storage
  `transferStore ctx S`: the caller's slot debited by `wad`, then the recipient's slot
  `balanceSlot (mask160 & cd[4])` credited by `wad` modulo `2^256`, the credit reading the
  debited storage. `transferStore_apart` reads it off for two distinct slots (every other slot
  unchanged), `transferStore_same` for a transfer to oneself (no change);
  `transferStore_debit_toNat` and `transferStore_credit_toNat` give the two balances as numbers.
* `transfer_reverts`: when value is sent or the balance is below `wad`, it halts exceptionally
  or reverts with no data and storage unchanged.
* `transfer_success_gas`: `transfer_success` without the halting case, under the hypotheses of
  `transfer_of_gas` stated about the call and the entry storage (no circuit words): the run
  returns `1`, uses exactly `8,662 + pA + pB` gas and leaves the refund counter as it was.

Not stated: the `Transfer` log the success path appends (`Tree.run`'s `log` node; it is in the
frame state's substate, not in its storage), and gas outside the pattern
`transfer_success_gas` names (zero balances, `wad = 0`, slots written earlier in the
transaction).

`senderSlot` and `recipientSlot` of `Weth9Gas` are these two slots (`senderSlot_eq`,
`recipientSlot_eq`).
-/

namespace Dreggference.Evm.Weth9
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

/-- `2^160 - 1`, the mask WETH9's ABI decoder applies to the recipient word. -/
def mask160 : Nat := 1461501637330902918203684832716283019655932542975

/-- WETH9's `balanceOf` slot of the address word `a`: `keccak(a ‖ 3)`. -/
def balanceSlot (a : U256) : U256 := Bytes.keccak (a.toBytes ++ (Nat.toU256 3).toBytes)

/-- The call's `wad`: the call data word at byte 36. -/
def wadOf (ctx : CallContext) : U256 := Bytes.toU256 (ctx.calldata.sliceD 36 32 0)

/-- The recipient's address word: `mask160 & cd[4]`. -/
def dstOf (ctx : CallContext) : U256 :=
  U256.and (Nat.toU256 mask160) (Bytes.toU256 (ctx.calldata.sliceD 4 32 0))

/-- The token's storage after a transfer from storage `S`: the caller's slot debited by `wad`,
then the recipient's slot credited by `wad`, the credit reading the debited storage. -/
def transferStore (ctx : CallContext) (S : U256 → U256) : U256 → U256 :=
  let a := balanceSlot ctx.caller.toU256
  let b := balanceSlot (dstOf ctx)
  let S1 : U256 → U256 := fun x => if x = a then S a - wadOf ctx else S x
  fun x => if x = b then S1 b + wadOf ctx else S1 x

/-! ## The path's expressions -/

/-- The key of the caller's balance slot, as the lifted tree has it. -/
def kSender : Expr := .keccak (.cons (.env .caller) (.cons (.lit 3) .nil))

/-- The key of the recipient's balance slot. -/
def kRecipient : Expr := .keccak (.cons (.op2 .and (.lit mask160) (.arg (.lit 0) 4)) (.cons (.lit 3) .nil))

def vDebit : Expr := .op2 .sub (.load .init kSender) (.arg (.lit 0) 36)

def vCredit : Expr := .op2 .add (.load (.write .init kSender vDebit) kRecipient) (.arg (.lit 0) 36)

/-- The first branch: no value sent. -/
def cValue : Expr := .op1 .iszero (.env .callvalue)

/-- The second branch: the caller's balance is not below `wad`. -/
def cFunds : Expr := .op1 .iszero (.op2 .lt (.load .init kSender) (.arg (.lit 0) 36))

set_option maxRecDepth 100000 in
/-- The three paths of `transferRel` and the success path's writes and loads, by kernel
evaluation of the lifted relation. -/
theorem transferRel_paths :
    transferPath.1 = [(cValue, true), (cFunds, true)] ∧
    transferPath.2.writes = [(kSender, vDebit), (kRecipient, vCredit)] ∧
    transferSpec.plan.loads = [kSender, kRecipient] ∧
    (pathOf transferRel transferBalanceDirs).1 = [(cValue, true), (cFunds, false)] ∧
    (pathOf transferRel [false]).1 = [(cValue, false)] := by
  decide +kernel

section
variable (ctx : CallContext) (S : U256 → U256)

theorem kSender_eval : kSender.eval { ctx, store := S } = balanceSlot ctx.caller.toU256 := by
  simp [kSender, balanceSlot, Expr.eval, Data.bytes, EnvOp.read]

theorem kRecipient_eval : kRecipient.eval { ctx, store := S } = balanceSlot (dstOf ctx) := by
  simp [kRecipient, balanceSlot, dstOf, Expr.eval, Data.bytes, Op2.fn, toU256_zero_toNat]

theorem cValue_eval : decide (cValue.eval { ctx, store := S } ≠ 0) = decide (ctx.value = 0) := by
  simp only [cValue, Expr.eval, Op1.fn, EnvOp.read]
  exact decide_eq_decide.mpr U256.eqCheck_ne_zero_iff

theorem cFunds_eval : decide (cFunds.eval { ctx, store := S } ≠ 0) =
    decide ((wadOf ctx).toNat ≤ (S (balanceSlot ctx.caller.toU256)).toNat) := by
  have hk := kSender_eval ctx S
  simp only [cFunds, Expr.eval, Op1.fn, Op2.fn, Store.eval, toU256_zero_toNat, Nat.zero_add] at hk ⊢
  rw [hk]
  apply decide_eq_decide.mpr
  rw [U256.eqCheck_ne_zero_iff, U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat]
  simp only [wadOf, Nat.not_lt]

/-- The path's writes, applied to the entry storage, are `transferStore`. -/
theorem transfer_writes :
    applyWrites { ctx, store := S } transferPath.2.writes S = transferStore ctx S := by
  rw [transferRel_paths.2.1]
  have h1 := kSender_eval ctx S
  have h2 := kRecipient_eval ctx S
  funext x
  simp only [applyWrites, transferStore, vDebit, vCredit, Expr.eval, Store.eval, Op2.fn, h1, h2]
  rfl

end

theorem senderSlot_eq (ctx : CallContext) (s : Frame.State) :
    senderSlot ctx s = balanceSlot ctx.caller.toU256 := by
  unfold senderSlot
  rw [transferRel_paths.2.2.1]
  exact kSender_eval ctx _

theorem recipientSlot_eq (ctx : CallContext) (s : Frame.State) :
    recipientSlot ctx s = balanceSlot (dstOf ctx) := by
  unfold recipientSlot
  rw [transferRel_paths.2.2.1]
  exact kRecipient_eval ctx _

/-! ## Reading the storage after -/

section
variable (ctx : CallContext) (S : U256 → U256)

/-- Two distinct slots: the caller's is debited, the recipient's credited, every other slot is
unchanged. -/
theorem transferStore_apart (hab : balanceSlot ctx.caller.toU256 ≠ balanceSlot (dstOf ctx)) :
    transferStore ctx S (balanceSlot ctx.caller.toU256) =
        S (balanceSlot ctx.caller.toU256) - wadOf ctx ∧
      transferStore ctx S (balanceSlot (dstOf ctx)) = S (balanceSlot (dstOf ctx)) + wadOf ctx ∧
      ∀ x, x ≠ balanceSlot ctx.caller.toU256 → x ≠ balanceSlot (dstOf ctx) →
        transferStore ctx S x = S x := by
  refine ⟨?_, ?_, ?_⟩
  · simp [transferStore, hab]
  · simp [transferStore, Ne.symm hab]
  · intro x ha hb
    simp [transferStore, ha, hb]

/-- A transfer to oneself leaves storage as it was. -/
theorem transferStore_same (hab : balanceSlot ctx.caller.toU256 = balanceSlot (dstOf ctx)) :
    transferStore ctx S = S := by
  funext x
  simp only [transferStore]
  rw [← hab]
  by_cases hx : x = balanceSlot ctx.caller.toU256
  · subst hx
    simp [U256.sub_add_cancel]
  · simp [hx]

/-- The caller's balance after, as a number, when it held at least `wad`. -/
theorem transferStore_debit_toNat (hab : balanceSlot ctx.caller.toU256 ≠ balanceSlot (dstOf ctx))
    (hf : (wadOf ctx).toNat ≤ (S (balanceSlot ctx.caller.toU256)).toNat) :
    (transferStore ctx S (balanceSlot ctx.caller.toU256)).toNat =
      (S (balanceSlot ctx.caller.toU256)).toNat - (wadOf ctx).toNat := by
  rw [(transferStore_apart ctx S hab).1]
  exact U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr hf)

/-- The recipient's balance after, as a number: plus `wad` modulo `2^256`. -/
theorem transferStore_credit_toNat (hab : balanceSlot ctx.caller.toU256 ≠ balanceSlot (dstOf ctx)) :
    (transferStore ctx S (balanceSlot (dstOf ctx))).toNat =
      ((S (balanceSlot (dstOf ctx))).toNat + (wadOf ctx).toNat) % 2 ^ 256 := by
  rw [(transferStore_apart ctx S hab).2.1, U256.toNat_add]
  rfl

end

/-! ## The closed forms -/

private theorem ret_one (env : Env) (e : Frame.State) :
    Ending.ret.res (((Data.cons (.lit 1) .nil).bytes env).take 32) e =
      .finished (Nat.toU256 1).toBytes e := by
  simp only [Ending.res, Data.bytes, Expr.eval, List.append_nil]
  rw [List.take_of_length_le (by rw [U256.length_toBytes])]

private theorem conds2 (env : Env) (c1 c2 : Expr) (b1 b2 : Bool)
    (h1 : decide (c1.eval env ≠ 0) = b1) (h2 : decide (c2.eval env ≠ 0) = b2) :
    CondsHold env [(c1, b1), (c2, b2)] := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h1
  · exact h2

/-- **The successful transfer.** For every call context running the deployed WETH9 bytes on
`transfer` call data (`hcode`, `hargs`, `hcd`) and every frame state at its first instruction
(`hs`, `hm`): if no value is sent and the caller's balance slot holds at least `wad`, Jaune's run
of the frame halts exceptionally (out of gas, or the write in a static call) or returns the
32-byte word `1` with the token's storage `transferStore ctx` of its entry storage. -/
theorem transfer_success (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hv : ctx.value = 0)
    (hf : (wadOf ctx).toNat ≤ (storeOf ctx s (balanceSlot ctx.caller.toU256)).toNat) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
        storeOf ctx e' = transferStore ctx (storeOf ctx s) := by
  obtain ⟨hp, _, _, _, _⟩ := transferRel_paths
  obtain ⟨_, _, _, _, hleaf⟩ := transferSpec_shape
  have hc : CondsHold { ctx, store := storeOf ctx s } transferPath.1 := by
    rw [hp]
    exact conds2 _ _ _ _ _ (by rw [cValue_eval]; simpa using hv) (by rw [cFunds_eval]; simpa using hf)
  have hr := (transfer_rel ctx hcode args hargs hcd s hs hm).trans
    (walk_run _ transferRel transferDirs transferPath.1 transferPath.2
      (transfer_walk.trans (congrArg some (Prod.eta _).symm)) hc (strip s))
  rcases run_linear _ transferPath.2 hleaf (strip s) with h | ⟨e', h, hst⟩
  · exact Or.inl (h.imp fun _ h => hr.trans h)
  · refine Or.inr ⟨e', (hr.trans h).trans (ret_one _ e'), ?_⟩
    rw [hst]
    exact transfer_writes ctx (storeOf ctx s)

/-- **The reverting transfer.** Under the hypotheses of `transfer_success` on the call and the
frame, if value is sent or the caller's balance slot holds less than `wad`, Jaune's run of the
frame halts exceptionally or reverts with no data in a state whose token storage is its entry
storage. -/
theorem transfer_reverts (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hr : ctx.value ≠ 0 ∨
      (storeOf ctx s (balanceSlot ctx.caller.toU256)).toNat < (wadOf ctx).toNat) :
    (∃ v, Res.of (Frame.run ⟨0, ctx, s⟩) = .halted v) ∨
      ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .reverted [] e' ∧ storeOf ctx e' = storeOf ctx s := by
  obtain ⟨_, _, _, hpb, hpv⟩ := transferRel_paths
  -- The path taken, its conditions holding, and its shape.
  obtain ⟨ds, hw, hc, hwr, hleaf⟩ : ∃ ds, (transferRel.walk ds).isSome = true ∧
      CondsHold { ctx, store := storeOf ctx s } (pathOf transferRel ds).1 ∧
      (pathOf transferRel ds).2.writes = [] ∧
      (pathOf transferRel ds).2.leaf = some (.revert, .nil, 0) := by
    by_cases hv : ctx.value = 0
    · have hlt := hr.resolve_left (not_not.mpr hv)
      obtain ⟨hw, hwr, hleaf, _⟩ := transferBalanceRevert_shape
      refine ⟨transferBalanceDirs, hw, ?_, hwr, hleaf⟩
      rw [hpb]
      exact conds2 _ _ _ _ _ (by rw [cValue_eval]; simpa using hv)
        (by rw [cFunds_eval]; simpa using hlt)
    · obtain ⟨hw, hwr, hleaf, _⟩ := valueRevertSpec_transfer
      refine ⟨[false], hw, ?_, hwr, hleaf⟩
      rw [hpv]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      rw [cValue_eval]
      simpa using hv
  have hr := (transfer_rel ctx hcode args hargs hcd s hs hm).trans
    (walk_run _ transferRel ds (pathOf transferRel ds).1 (pathOf transferRel ds).2
      ((walk_pathOf hw).trans (congrArg some (Prod.eta _).symm)) hc
      (strip s))
  rcases run_linear _ (pathOf transferRel ds).2 hleaf (strip s) with h | ⟨e', h, hst⟩
  · exact Or.inl (h.imp fun _ h => hr.trans h)
  · refine Or.inr ⟨e', (hr.trans h).trans rfl, ?_⟩
    rw [hst, hwr]
    rfl

set_option maxRecDepth 100000 in
/-- **The successful transfer with enough gas.** `transfer_success` without its halting case, and
with the gas: in a frame that is not static (`hstat`), under rules with EIP-2929 access and one
gas dimension (`hpr`), net-metered `SSTORE` with the stipend sentry (`hnet`, `hsen`), for a
transfer of a nonzero `wad` between two distinct balance slots that are nonzero, unchanged since
the transaction started (`hoA`, `hoB`) and written to nonzero values (`hnA`: the caller's balance
is not exactly `wad`; `hnB`: the credit does not wrap to zero), with `pA`, `pB` the price of the
first read of each slot (100 warm, 2,100 cold) and at least `8,662 + pA + pB` gas: the run returns
`1` with `transferStore`'s storage, exactly `8,662 + pA + pB` less gas, and the refund counter it
found. This is `transfer_of_gas` with its hypotheses about the call and the entry storage instead
of a circuit's public words. -/
theorem transfer_success_gas (ctx : CallContext) (hcode : ctx.code = code) (args : Bytes)
    (hargs : args.length = 64) (hcd : ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty)
    (hv : ctx.value = 0)
    (hf : (wadOf ctx).toNat ≤ (storeOf ctx s (balanceSlot ctx.caller.toU256)).toNat)
    (hpr : Priced ctx.block.rules) (hnet : ctx.block.rules.sstore.netMetering = true)
    (hsen : ctx.block.rules.sstore.stipendSentry = true) (hstat : ctx.isStatic = false)
    (hab : balanceSlot ctx.caller.toU256 ≠ balanceSlot (dstOf ctx))
    (hoA : origOf ctx s (balanceSlot ctx.caller.toU256) = storeOf ctx s (balanceSlot ctx.caller.toU256))
    (hoB : origOf ctx s (balanceSlot (dstOf ctx)) = storeOf ctx s (balanceSlot (dstOf ctx)))
    (hcA : storeOf ctx s (balanceSlot ctx.caller.toU256) ≠ 0)
    (hcB : storeOf ctx s (balanceSlot (dstOf ctx)) ≠ 0) (hw0 : wadOf ctx ≠ 0)
    (hnA : storeOf ctx s (balanceSlot ctx.caller.toU256) ≠ wadOf ctx)
    (hnB : storeOf ctx s (balanceSlot (dstOf ctx)) + wadOf ctx ≠ 0) (pA pB : Nat)
    (hpA : (if (gaugeOf ctx s).warm (balanceSlot ctx.caller.toU256) then 100 else 2100) = pA)
    (hpB : (if (gaugeOf ctx s).warm (balanceSlot (dstOf ctx)) then 100 else 2100) = pB)
    (hgas : 8662 + pA + pB ≤ s.machine.gasLeft) :
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
      storeOf ctx e' = transferStore ctx (storeOf ctx s) ∧
      e'.machine.gasLeft = s.machine.gasLeft - (8662 + pA + pB) ∧
      e'.substate.refund = s.substate.refund := by
  obtain ⟨hp, hwr, hld, _, _⟩ := transferRel_paths
  obtain ⟨_, _, _, _, hleaf⟩ := transferSpec_shape
  have hsp := transferPath_spine
  rw [hld, hwr] at hsp
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hsp
  have hc : CondsHold { ctx, store := storeOf ctx s } transferPath.1 := by
    rw [hp]
    exact conds2 _ _ _ _ _ (by rw [cValue_eval]; simpa using hv) (by rw [cFunds_eval]; simpa using hf)
  have hr := (transfer_rel ctx hcode args hargs hcd s hs hm).trans
    (walk_run _ transferRel transferDirs transferPath.1 transferPath.2
      (transfer_walk.trans (congrArg some (Prod.eta _).symm)) hc (strip s))
  -- the path's keys and written values at the call
  have hkA := kSender_eval ctx (storeOf ctx s)
  have hkB := kRecipient_eval ctx (storeOf ctx s)
  have hvA : vDebit.eval { ctx, store := storeOf ctx s } =
      storeOf ctx s (balanceSlot ctx.caller.toU256) - wadOf ctx := by
    simp only [vDebit, Expr.eval, Store.eval, Op2.fn, hkA]; rfl
  have hvB : vCredit.eval { ctx, store := storeOf ctx s } =
      storeOf ctx s (balanceSlot (dstOf ctx)) + wadOf ctx := by
    simp only [vCredit, vDebit, Expr.eval, Store.eval, Op2.fn, hkA, hkB, Ne.symm hab, ↓reduceIte]; rfl
  have hle : wadOf ctx ≤ storeOf ctx s (balanceSlot ctx.caller.toU256) :=
    U256.le_iff_toNat_le_toNat.mpr hf
  have hwpos : (wadOf ctx).toNat ≠ 0 := fun h => hw0 (U256.toNat_inj _ _ (by rw [h]; rfl))
  have hnewA : storeOf ctx s (balanceSlot ctx.caller.toU256) - wadOf ctx ≠
      (gaugeOf ctx s).cur (balanceSlot ctx.caller.toU256) := by
    intro h
    have := congrArg U256.toNat h
    rw [U256.toNat_sub_eq_of_le _ _ hle] at this
    exact hwpos (by change _ = (storeOf ctx s _).toNat at this; omega)
  have hnewB : storeOf ctx s (balanceSlot (dstOf ctx)) + wadOf ctx ≠
      (gaugeOf ctx s).cur (balanceSlot (dstOf ctx)) := by
    intro h
    have h2 := congrArg U256.toNat h
    change _ = (storeOf ctx s _).toNat at h2
    rw [U256.toNat_add] at h2
    have hb := U256.toNat_lt (storeOf ctx s (balanceSlot (dstOf ctx)))
    have hw := U256.toNat_lt (wadOf ctx)
    simp only [Nat.lowBits] at h2
    by_cases ho : (storeOf ctx s (balanceSlot (dstOf ctx))).toNat + (wadOf ctx).toNat < 2 ^ 256
    · rw [Nat.mod_eq_of_lt ho] at h2; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hvA0 : storeOf ctx s (balanceSlot ctx.caller.toU256) - wadOf ctx ≠ 0 := by
    intro h
    have := congrArg U256.toNat h
    rw [U256.toNat_sub_eq_of_le _ _ hle, U256.toNat_zero] at this
    exact hnA (U256.toNat_inj _ _ (by omega))
  obtain ⟨g', hmeter, hgg, hgr⟩ := meter_transfer_pattern hpr hnet hsen (origOf ctx s)
    { ctx, store := storeOf ctx s } hstat kSender kSender kSender vDebit kRecipient kRecipient vCredit
    484 191 16 107 16 1948 (gaugeOf ctx s) _ _ _ _ hkA hkA hkA hvA hkB hkB hvB (Ne.symm hab)
    hoA hoB hcA hcB hnewA hnewB hvA0 hnB pA pB hpA hpB (by show _ ≤ s.machine.gasLeft; omega)
  have hlf : transferPath.2.leaf.isSome = true := by rw [hleaf]; rfl
  have hm' : transferPath.2.meter ctx.block.rules (origOf ctx (strip s)) { ctx, store := storeOf ctx s }
      (gaugeOf ctx (strip s)) = some g' := by
    rw [meter_spine _ _ _ transferPath.2 hlf, hsp]; exact hmeter
  obtain ⟨e', hrun, hge, hst⟩ :=
    run_linear_metered { ctx, store := storeOf ctx s } hpr hstat transferPath.2 hleaf (strip s) hm'
  refine ⟨e', (hr.trans hrun).trans (ret_one _ e'), ?_, ?_, ?_⟩
  · rw [hst]
    exact transfer_writes ctx (storeOf ctx s)
  · show (gaugeOf ctx e').gas = _
    rw [hge, hgg]
    show s.machine.gasLeft - _ = _
    omega
  · show (gaugeOf ctx e').refund = _
    rw [hge, hgr]
    rfl

#assert_std_axioms transfer_success transfer_reverts transfer_success_gas transferStore_apart
  transferStore_same

end Dreggference.Evm.Weth9
