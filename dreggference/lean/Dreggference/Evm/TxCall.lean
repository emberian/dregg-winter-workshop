-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TxEnvelope
import Dreggference.Evm.SymWorld
import Dreggference.Evm.SymGas
import Dreggference.Evm.SymPath
import Dreggference.Evm.LowerStatement

/-!
# A call to lifted code as one transaction: the frame statement and the envelope around it

`FrameRuns t code cd caller value reads R` is what a frame circuit must establish about the
top-level frame of a call: for every call context running `code` at `t` on the call data `cd`
from `caller` with `value`, not static, under EIP-2929 pricing with net-metered `SSTORE` and the
stipend sentry, and every frame state at the first instruction with an empty stack and memory,
the recipient's storage as at the transaction's start, no storage key warm, the slots of `reads`
holding their words and at least `R.gas` gas: `Frame.run` finishes having written only the
recipient's storage, which is the entry storage with `R.writes` applied in order, with exactly
`R.gas` less gas, `R.refund` more refund and the logs `R.logs` appended. Every quantity of the
result is in closed form; the frame's run is Jaune's own.

`call_run`: on a fork with EIP-2929 access, one gas dimension, net metering and the sentry, for an
admitted transaction (no authorization list, no access-list storage key of `t`) to `t`, which
holds `code` (not empty, not a delegation designator) and is neither the sender nor the coinbase,
whose call data, sender and value are the frame's: if `FrameRuns` holds, `t`'s storage holds the
read words and the gas limit covers the intrinsic gas and `R.gas`, then `Transaction.run`
succeeds; its gas used is `max (used − min (used / quotient) R.refund) floor` with
`used = intrinsic + R.gas`; the sender's nonce is one more and its balance is less the gas used at
the effective price, the blob fee and the value; `t` has the value more and storage
`applyPairs R.writes` of its storage before; the coinbase has the gas used at the priority fee
more; every other account is as it was; the receipt has status 1, the block's cumulative gas and
the logs `R.logs`.

`Tree.logsOf`, `run_linear_logs`: the logs a branch-free lifted tree appends, in closed form, for
frame statements of lifted paths.
-/

namespace Dreggference.Evm.TxCall
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TxEnvelope
set_option autoImplicit false

/-! ## The frame statement -/

/-- What the frame does, in closed form: the slots it writes with their words, in order, the gas
it uses, the refund it adds and the logs it appends. -/
structure FrameOut where
  writes : List (U256 × U256)
  gas : Nat
  refund : Nat
  logs : List Log

/-- **What a frame circuit establishes.** For every call context running `code` at `t` on call
data `cd` from `caller` with `value` (not static, priced by EIP-2929 in one gas dimension,
net-metered with the stipend sentry) and every frame state at the first instruction with an empty
stack and memory, the recipient's storage unchanged since the transaction started, no storage key
of it warm, the words `reads` in their slots and at least `R.gas` gas: the frame finishes, writes
only the recipient's storage, leaves it as `R.writes` applied to it, uses exactly `R.gas`, adds
`R.refund` to the refund counter and appends `R.logs`. -/
def FrameRuns (t : Address) (code : ByteArray) (cd : Bytes) (caller : Address) (value : U256)
    (reads : List (U256 × U256)) (R : FrameOut) : Prop :=
  ∀ (ctx : CallContext) (s : Frame.State),
    ctx.recipient = t → ctx.code = code → ctx.calldata = cd → ctx.caller = caller → ctx.value = value →
    ctx.isStatic = false → Priced ctx.block.rules → ctx.block.rules.sstore.netMetering = true →
    ctx.block.rules.sstore.stipendSentry = true →
    s.machine.stack = [] → s.machine.memory = .empty →
    (∀ k, origOf ctx s k = storeOf ctx s k) → (∀ k, (gaugeOf ctx s).warm k = false) →
    (∀ r ∈ reads, storeOf ctx s r.1 = r.2) → R.gas ≤ s.machine.gasLeft →
    ∃ out e, Frame.run ⟨0, ctx, s⟩ = .ok (.finished out e) ∧ WritesOnlyStorage t s e ∧
      storeOf ctx e = applyPairs R.writes (storeOf ctx s) ∧
      e.machine.gasLeft = s.machine.gasLeft - R.gas ∧
      e.substate.refund = s.substate.refund + R.refund ∧
      e.substate.logs = s.substate.logs ++ R.logs

/-! ## The transaction around it -/

theorem warm_false {tx : Jaune.Transaction} {t : Address} (h : ∀ k, (t, k) ∉ warmKeys tx) (k : U256) :
    decide ((t, k) ∈ warmKeys tx) = false := decide_eq_false (h k)

/-- With no access list, no storage key is warm at the frame's entry. -/
theorem warmKeys_nil {tx : Jaune.Transaction} (hal : tx.accessList = []) (x : Address × U256) :
    x ∉ warmKeys tx := by
  unfold warmKeys; rw [hal]; simp

/-- **A call to lifted code, as Jaune runs the transaction.** On rules with EIP-2929 access in one
gas dimension, net metering and the stipend sentry, for an admitted transaction to `t` with no
authorization list and no warm storage key of `t`, where `t` holds `code` (not empty, not a
delegation designator, not a precompile) and is neither the sender nor the coinbase (the sender
not the coinbase): if the frame statement holds for the transaction's call data, sender and value,
`t`'s storage holds the read words, and the gas limit less the intrinsic gas covers the frame's
gas, then `Transaction.run` succeeds with `gasUsed = max (used − min (used / q) R.refund) floor`
(`used` the intrinsic gas plus the frame's, `q` the fork's refund quotient, `floor` the call data
floor), the account effects of `TxEnvelope.run_writesOnlyStorage` with `t`'s storage
`applyPairs R.writes`, and a receipt with status 1 and the logs `R.logs`.

Who discharges the hypotheses: `hadm` is admission (`admit_eip1559`, `admit_legacy`); `hpr`,
`hnet`, `hsen` the fork; `hwk` the access list (`warmKeys_nil`); `hcode`, `hreads` the state's
opening at `t` (a circuit's account and storage pieces); `hne`, `hdel` the code (`decide`);
`hts`, `hsc`, `htc` three comparisons of addresses; `hF` the frame circuit; `hgas` the gas
limit against the intrinsic gas. -/
theorem call_run {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    {code : ByteArray} {reads : List (U256 × U256)} {R : FrameOut}
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hadm : Transaction.admit block state bout tx index = .ok a)
    (hpr : Priced block.rules) (hnet : block.rules.sstore.netMetering = true)
    (hsen : block.rules.sstore.stipendSentry = true)
    (hwk : ∀ k, (t, k) ∉ warmKeys tx)
    (hcode : (state.get t).code = code) (hne : code.size ≠ 0) (hdel : ¬ isValidDelegation code)
    (hts : t ≠ a.sender) (hsc : a.sender ≠ block.coinbase) (htc : t ≠ block.coinbase)
    (hF : FrameRuns t code tx.data a.sender tx.value.toU256 reads R)
    (hreads : ∀ r ∈ reads, (state.get t).storage.get r.1 = r.2)
    (hgas : R.gas ≤ tx.gasLimit - a.intrinsicGas) :
    let used := a.intrinsicGas + R.gas
    let gasUsed := max (used - min (used / block.rules.settlement.refundQuotient) R.refund)
      a.calldataFloorGasCost
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = gasUsed ∧
      (r.state.get a.sender).nonce = tx.nonce + 1 ∧
      (r.state.get a.sender).balance.toNat =
        (state.get a.sender).balance.toNat - gasUsed * a.effectiveGasPrice - blobFee block tx - tx.value ∧
      (r.state.get a.sender).code = (state.get a.sender).code ∧
      (r.state.get a.sender).storage = (state.get a.sender).storage ∧
      (r.state.get t).balance = (state.get t).balance + tx.value.toU256 ∧
      (r.state.get t).nonce = (state.get t).nonce ∧
      (r.state.get t).code = (state.get t).code ∧
      (∀ k, (r.state.get t).storage.get k = applyPairs R.writes (fun x => (state.get t).storage.get x) k) ∧
      (r.state.get block.coinbase).balance =
        (state.get block.coinbase).balance + (gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      (r.state.get block.coinbase).nonce = (state.get block.coinbase).nonce ∧
      (r.state.get block.coinbase).code = (state.get block.coinbase).code ∧
      (∀ b, b ≠ a.sender → b ≠ t → b ≠ block.coinbase → r.state.get b = state.get b) ∧
      (∀ b, b ≠ t → ¬ (r.state.get b).isEmpty → (r.state.get b).storage = (state.get b).storage) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gasUsed) R.logs ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gasUsed := by
  intro used gasUsed
  have hdelA : block.rules.delegatedCodeAddress (state.getCode t) = none := by
    simp only [State.getCode, hcode, ForkRules.delegatedCodeAddress]
    split
    · unfold getDelegatedCodeAddress
      rw [ite_eq_right_of_eq_false _ _ (eq_false hdel)]
    · rfl
  have hc : CallShape block state tx t := ⟨hsg, hto, hauth, hdelA, hpre⟩
  have hcodeNe : (state.get t).code.size ≠ 0 := by rw [hcode]; exact hne
  let ctx := context block state a tx t
  let s := entryState block state a tx t
  have hstore : storeOf ctx s = fun k => (state.get t).storage.get k := by
    funext k
    show ((entryState block state a tx t).world.state.get t).storage.get k = _
    rw [entry_target_storage hsg hadm hts hcodeNe]
  obtain ⟨out, e, hrun, hw, hst, hgl, hrf, hlg⟩ := hF ctx s rfl (by show state.getCode t = code; exact hcode)
    rfl rfl rfl rfl hpr hnet hsen rfl rfl
    (fun k => by rw [hstore]; exact entry_originalStorage k)
    (fun k => warm_false hwk k)
    (fun r hr => by rw [hstore]; exact hreads r hr) hgas
  have hErf : e.substate.refund = (R.refund : Int) := by rw [hrf]; show (0 : Int) + _ = _; omega
  obtain ⟨r, out', hrun', hgs, hn, hb, hsc', hss', htb, htn, htc', hcb, hcn, hcc, hoth, hstor, htstor, hrec,
      hcum, hblk, _⟩ :=
    run_writesOnlyStorage hc hadm hrun (by rw [hErf]; omega) hw hts hsc htc
  have hgasU : (settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      e.substate.refund.toNat 0).gasUsed = gasUsed := by
    rw [settle_gas_none hsg, hgl, hErf]
    show max (tx.gasLimit - (tx.gasLimit - a.intrinsicGas - R.gas) -
      min ((tx.gasLimit - (tx.gasLimit - a.intrinsicGas - R.gas)) / _) (R.refund : Int).toNat) _ = _
    have hig := (admitted_facts hsg hadm).2.2.2.2.2.1
    rw [show tx.gasLimit - (tx.gasLimit - a.intrinsicGas - R.gas) = used by omega, Int.toNat_natCast]
  rw [hgasU] at hb hcb hrec hcum hblk
  have htne : ¬ (r.state.get t).isEmpty := fun he => hcodeNe (htc' ▸ he.1)
  have hlogs : e.substate.logs = R.logs := by rw [hlg]; rfl
  refine ⟨r, out', hrun', by rw [hgs]; exact hgasU, hn, hb, hsc', hss', htb, htn, htc', fun k => ?_, hcb, hcn, hcc,
    hoth, hstor, by rw [hrec, hlogs], hcum, hblk⟩
  rw [htstor htne]
  show storeOf ctx e k = _
  rw [hst, hstore]

#assert_std_axioms call_run

/-! ## The logs of a branch-free lifted tree -/

/-- The logs a branch-free tree appends, in order, read in `env`. -/
def Tree.logsOf (env : Env) : Tree → List Log
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k => Tree.logsOf env k
  | .log ts d k => ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩ :: Tree.logsOf env k
  | _ => []

theorem applyStoreTouch_logs (rules : ForkRules) (a : Address) (t : StoreTouch) (s : Frame.State) :
    (s.applyStoreTouch rules a t).substate.logs = s.substate.logs := by
  obtain ⟨rs, wk, nr, ra, w⟩ := t
  cases w with
  | none => cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl
  | some w => cases w <;> cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

theorem effStep_sload_logs {ctx : CallContext} {k : U256} {e e' : Frame.State}
    (h : effStep ctx .sload [k] e = .ok e') : e'.substate.logs = e.substate.logs := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    rw [stepCore_sload] at hs
    unfold Frame.State.liftRead at hs
    split at hs
    · cases hs
    · rename_i m t _
      cases hs
      exact (Frame.State.applyReadTouch_keeps _ _ _).2.2.1
  · cases h

theorem effStep_sstore_logs {ctx : CallContext} {k v : U256} {e e' : Frame.State}
    (h : effStep ctx .sstore [k, v] e = .ok e') : e'.substate.logs = e.substate.logs := by
  unfold effStep at h
  split at h
  · rename_i s hs
    cases h
    rw [stepCore_sstore] at hs
    unfold Frame.State.liftStore at hs
    split at hs
    · cases hs
    · rename_i m t _
      cases hs
      exact applyStoreTouch_logs _ _ _ _
  · cases h

/-- **A branch-free run appends exactly the tree's logs.** -/
theorem run_linear_logs (env : Env) : ∀ (t : Tree) {o : Ending} {d : Data} {n : Nat},
    t.leaf = some (o, d, n) → ∀ (e : Frame.State) (out : Bytes) (e' : Frame.State),
      t.run env e = o.res out e' → e'.substate.logs = e.substate.logs ++ Tree.logsOf env t := by
  intro t
  induction t with
  | charge m k ih =>
    intro o d n hl e out e' h
    simp only [Tree.run] at h
    split at h
    · exact (ih hl _ out e' h).trans (by simp [Tree.logsOf]; rfl)
    · cases o <;> cases h
  | grow m sz rs k ih =>
    intro o d n hl e out e' h
    simp only [Tree.run] at h
    split at h
    · exact (ih hl _ out e' h).trans (by simp [Tree.logsOf]; rfl)
    · cases o <;> cases h
  | sload key k ih =>
    intro o d n hl e out e' h
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      rw [ih hl _ out e' h, effStep_sload_logs he1]; rfl
    · cases o <;> cases h
  | sstore key v k ih =>
    intro o d n hl e out e' h
    simp only [Tree.run] at h
    split at h
    · rename_i e1 he1
      rw [ih hl _ out e' h, effStep_sstore_logs he1]; rfl
    · cases o <;> cases h
  | log ts d k ih =>
    intro o d' n hl e out e' h
    simp only [Tree.run] at h
    split at h
    · cases o <;> cases h
    · rw [ih hl _ out e' h]
      simp [Tree.logsOf, Frame.State.addLog, Substate.addLog]
  | ret d n =>
    intro o d' n' hl e out e' h
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    simp only [Tree.run, Ending.res, Res.finished.injEq] at h
    rw [← h.2]; simp [Tree.logsOf]
  | revert d n =>
    intro o d' n' hl e out e' h
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    simp only [Tree.run, Ending.res, Res.reverted.injEq] at h
    rw [← h.2]; simp [Tree.logsOf]
  | stop =>
    intro o d n hl e out e' h
    simp only [Tree.leaf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    simp only [Tree.run, Ending.res, Res.finished.injEq] at h
    rw [← h.2]; simp [Tree.logsOf]
  | _ => intro o d n hl; cases hl

#assert_std_axioms run_linear_logs

end Dreggference.Evm.TxCall
