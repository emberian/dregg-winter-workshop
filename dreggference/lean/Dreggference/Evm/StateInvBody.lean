-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateInvFrame
import Dreggference.Evm.TxEnvelope

/-!
# The two state invariants through `Body.step`

`Body.step_ok`: on a fork from Paris on without state gas (`Rules`), every operation of a block
body (a system call, a transaction, the withdrawals, the deposit requests, a request call, the
proof-of-work rewards, the access-list build and its limit) takes a state with `NoEmpty` and
`StorInv X` to one with both (`StateOk X`). `Block.runBody_ok` folds it over the body.

A transaction charges its sender (a nonce increment below `2^64 - 1`, which admission
establishes: `TxEnvelope.admitted_facts`), applies its authorization tuples (each sets a code
and increments a nonce that matched a tuple's nonce below `2^64 - 1`), runs one top-level frame
(`Frame.runTop_inv`) and settles: credits, the self-destructs and the touched-account sweep,
which only delete accounts.
-/

namespace Dreggference.Evm.StateInv

open Jaune

/-- Both invariants of a state between block operations. -/
def StateOk (X : Address → Prop) (st : State) : Prop := NoEmpty st ∧ StorInv X st

theorem StateOk.inv {X : Address → Prop} {st : State} (h : StateOk X st) : Inv X st st :=
  Inv.base h.1 h.2

theorem Inv.ok {X : Address → Prop} {w0 st : State} (h : Inv X w0 st) : StateOk X st := ⟨h.1, h.2.1⟩

theorem ok_addBalance {X : Address → Prop} {st : State} (h : StateOk X st) (a : Address) (v : U256) :
    StateOk X (st.addBalance a v) := (inv_addBalance h.inv a v).ok

theorem ok_foldl_destroy {X : Address → Prop} :
    ∀ (l : List Address) {st : State}, StateOk X st → StateOk X (l.foldl destroyAccount st)
  | [], _, h => h
  | a :: l, _, h => ok_foldl_destroy l (inv_destroyAccount h.1 h.2 a)

theorem ok_sweep {X : Address → Prop} (rules : ForkRules) :
    ∀ (l : List Address) {st : State}, StateOk X st → StateOk X (sweepTouchedAccounts rules l st) := by
  intro l st h
  unfold sweepTouchedAccounts
  split
  · induction l generalizing st with
    | nil => exact h
    | cons a l ih =>
      simp only [List.foldl_cons]
      apply ih
      split
      · exact inv_destroyAccount h.1 h.2 a
      · exact h
  · exact h

theorem ne_writeErase {w : State} (h : NoEmpty w) (a : Address) (f : Account → Account) :
    NoEmpty (w.writeAccount .erase a f) := by
  intro b acc hb
  by_cases hba : b = a
  · subst hba
    rw [getElem?_writeErase_self] at hb
    split at hb
    · cases hb
    · cases hb; assumption
  · rw [getElem?_writeAccount_ne w _ hba f] at hb; exact h b acc hb

theorem get_writeErase_ne (w : State) {a b : Address} (h : b ≠ a) (f : Account → Account) :
    (w.writeAccount .erase a f).get b = w.get b := get_congr (getElem?_writeAccount_ne w _ h f)

/-- The nonce an erasing write leaves: the written one, or 0 when the account is erased. -/
theorem nonce_writeErase (w : State) (a : Address) (f : Account → Account) :
    ((w.writeAccount .erase a f).get a).nonce = (f (w.get a)).nonce ∨
      ((w.writeAccount .erase a f).get a).nonce = 0 := by
  by_cases he : (f (w.get a)).isEmpty
  · exact .inr (by rw [get_of_none (by rw [getElem?_writeErase_self, if_pos he])]; rfl)
  · exact .inl (by rw [get_writeErase_nonempty w a f he])

/-- A delegation write: a code, then a nonce increment from a nonce below `2^64 - 1`. -/
theorem ok_delegation {X : Address → Prop} {st : State} (h : StateOk X st) (a : Address)
    (c : ByteArray) (hmax : (st.get a).nonce ≠ UInt64.max) :
    StateOk X ((st.setCode a c).incrementNonce a) := by
  have h1 : NoEmpty (st.setCode a c) := ne_writeErase h.1 a _
  have hm : ((st.setCode a c).get a).nonce ≠ UInt64.max := by
    rcases nonce_writeErase st a (fun ac => {ac with code := c}) with he | he <;>
      (unfold State.setCode; rw [he]) <;> first | exact hmax | decide
  have hn : ((st.setCode a c).get a).nonce + 1 ≠ 0 := UInt64.add_one_ne_zero hm
  refine ⟨ne_writeErase h1 a _, ?_⟩
  intro b hx hb0 hc0
  by_cases hba : b = a
  · subst hba
    unfold State.incrementNonce at hb0
    rw [get_writeErase_nonempty _ _ _ (fun he => hn he.2.1)] at hb0
    exact absurd hb0 hn
  · unfold State.incrementNonce at hb0 hc0 ⊢
    rw [get_writeErase_ne _ hba] at hb0 hc0 ⊢
    unfold State.setCode at hb0 hc0 ⊢
    rw [get_writeErase_ne _ hba] at hb0 hc0 ⊢
    exact h.2 b hx hb0 hc0

/-! ### The top-level message -/

namespace TopLevel

open Jaune.TopLevel

/-- A top-level input: the invariants on its checkpoint, the rules, and a call's code address
is its recipient, whose code (in the checkpoint) is the code. -/
def InputOk (X : Address → Prop) (input : Jaune.TopLevel.Input) : Prop :=
  StateOk X input.checkpoint.world.state ∧ Rules input.message.context.block.rules ∧
    (input.message.kind = .call →
      input.message.codeAddress = some input.message.context.recipient ∧
      input.message.context.code =
        input.checkpoint.world.state.getCode input.message.context.recipient)

theorem authorizationStep_ok {X : Address → Prop} {auth : Authorization} {input out : Input}
    {refund r : U256} (h : StateOk X input.checkpoint.world.state)
    (hs : authorizationStep auth input refund = .ok (out, r)) :
    StateOk X out.checkpoint.world.state ∧ out.message = input.message := by
  unfold authorizationStep at hs
  try dsimp only at hs
  by_cases hchain : (auth.chainId != input.message.context.block.chainId.toU256 && auth.chainId != 0) = true
  · simp only [hchain, ↓reduceIte] at hs
    cases hs; exact ⟨h, rfl⟩
  · simp only [hchain, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases hnonce : auth.nonce = UInt64.max
    · simp only [hnonce, ↓reduceIte] at hs
      cases hs; exact ⟨h, rfl⟩
    · simp only [hnonce, ↓reduceIte] at hs
      split at hs
      · cases hs; exact ⟨h, rfl⟩
      · cases hs
      · split at hs
        · cases hs; exact ⟨h, rfl⟩
        split at hs
        · cases hs; exact ⟨h, rfl⟩
        · rename_i hne
          cases hs
          refine ⟨?_, rfl⟩
          refine ok_delegation h _ _ ?_
          intro hm; apply hnonce
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          rw [← hne]; exact hm

theorem authorizationLoop_ok {X : Address → Prop} :
    ∀ (auths : List Authorization) {input out : Input} {refund r : U256},
      StateOk X input.checkpoint.world.state → authorizationLoop auths input refund = .ok (out, r) →
        StateOk X out.checkpoint.world.state ∧ out.message = input.message
  | [], _, _, _, _, h, hs => by cases hs; exact ⟨h, rfl⟩
  | auth :: rest, input, out, refund, r, h, hs => by
    unfold authorizationLoop at hs
    obtain ⟨⟨mid, r'⟩, hm, hs⟩ := Except.bind_eq_ok hs
    have ⟨hc, he⟩ := authorizationStep_ok h hm
    have ⟨hc', he'⟩ := authorizationLoop_ok rest hc hs
    exact ⟨hc', he'.trans he⟩

theorem applyAuthorizations_ok {X : Address → Prop} {input out : Input} {refund : Nat}
    (h : InputOk X input) (hk : input.message.kind = .call)
    (hs : applyAuthorizations input = .ok (out, refund)) :
    InputOk X out ∧ out.message.kind = .call := by
  unfold applyAuthorizations at hs
  split at hs
  · cases hs; exact ⟨h, hk⟩
  · obtain ⟨⟨authorized, r⟩, ha, hs⟩ := Except.bind_eq_ok hs
    have ⟨hc, he⟩ := authorizationLoop_ok _ h.1 ha
    dsimp only at hs
    split at hs
    · cases hs
    · rename_i address hca
      cases hs
      have hca' : some address = some input.message.context.recipient := by
        rw [← hca, he]; exact (h.2.2 hk).1
      cases hca'
      refine ⟨⟨hc, by rw [he]; exact h.2.1, fun _ => ⟨by rw [he]; exact (h.2.2 hk).1, ?_⟩⟩, ?_⟩
      · show authorized.checkpoint.world.state.getCode _ = _
        rw [he]
      · show authorized.message.kind = .call
        rw [he]; exact hk

theorem delegatedCodeAddress_size {rules : ForkRules} {code : ByteArray} {d : Address}
    (h : rules.delegatedCodeAddress code = some d) : code.size ≠ 0 := by
  unfold ForkRules.delegatedCodeAddress at h
  split at h
  · exact designator_size h
  · cases h

theorem resolveCodeDelegation_ok {X : Address → Prop} {input : Input} (h : InputOk X input)
    (hk : input.message.kind = .call) :
    FrameOk X ⟨(resolveCodeDelegation input).message, (resolveCodeDelegation input).checkpoint⟩ := by
  obtain ⟨⟨h1, h2⟩, hr, hc⟩ := h
  have hcode := (hc hk).2
  unfold resolveCodeDelegation
  dsimp only
  split
  · rename_i hn
    refine ⟨h1, h2, hr, ?_⟩
    show match input.message.kind with
      | .call => _ | .create => _
    rw [hk]
    intro hsz
    rw [hcode] at hsz
    exact .inr hsz
  · rename_i d hd
    refine ⟨h1, h2, hr, ?_⟩
    show match input.message.kind with
      | .call => _ | .create => _
    rw [hk]
    intro _
    have := delegatedCodeAddress_size hd
    rw [hcode] at this
    exact .inr this

theorem not_live_of_noCollision {st : State} {a : Address}
    (h : accountHasCodeOrNonce st a = false) : ¬ Live st a := by
  unfold accountHasCodeOrNonce State.getNonce State.getCode at h
  rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩
  rintro (hn | hc)
  · apply hn
    have h1' : ¬ (0 < (st.get a).nonce) := by simpa using h1
    rw [UInt64.lt_iff_toNat_lt] at h1'
    apply UInt64.toNat_inj.mp
    have hz : (0 : UInt64).toNat = 0 := rfl
    rw [hz] at h1' ⊢
    omega
  · apply hc
    have h2' : (st.get a).code.isEmpty = true := by simpa using h2
    simpa [ByteArray.isEmpty] using h2'

theorem prepareWithoutStateGas_ok {X : Address → Prop} {input : Input} (h : InputOk X input)
    {p : Prepared} (hp : prepareWithoutStateGas input = .ok p) :
    match p with
    | .refused _ => True
    | .frame message s _ => FrameOk X ⟨message, s⟩ := by
  unfold prepareWithoutStateGas at hp
  split at hp
  · rename_i hk
    split at hp
    · cases hp; trivial
    · rename_i hcol
      cases hp
      refine ⟨h.1.1, h.1.2, h.2.1, ?_⟩
      show match input.message.kind with
        | .call => _ | .create => _
      rw [hk]
      exact not_live_of_noCollision (by simpa using hcol)
  · rename_i hk
    obtain ⟨⟨authorized, r⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    have ⟨hi, hk'⟩ := applyAuthorizations_ok h hk ha
    exact resolveCodeDelegation_ok hi hk'

/-- **A settled top-level message keeps both invariants**, for a refusal, a failed frame and a
successful one. -/
theorem run_ok {X : Address → Prop} {input : Input} (h : InputOk X input) {run : Result}
    (hr : TopLevel.run input = .ok run) : StateOk X (run.settlement input).state := by
  unfold TopLevel.run at hr
  obtain ⟨prepared, hp, hr⟩ := Except.bind_eq_ok hr
  simp only [prepare, h.2.1.2] at hp
  have hpo := prepareWithoutStateGas_ok h hp
  cases prepared with
  | refused reason =>
    cases hr
    cases reason <;> exact h.1
  | frame message s refund =>
    change (Frame.runTop ⟨message, s⟩).map (Result.frame ⟨message, s⟩ refund) = .ok run at hr
    cases accepted : Frame.runTop ⟨message, s⟩ with
    | error => rw [accepted] at hr; cases hr
    | ok top =>
      rw [accepted] at hr
      cases hr
      have result := congrArg (Except.map Frame.TopResult.result) accepted
      have hw := Frame.runTop_inv hpo result
      unfold Result.settlement
      dsimp only
      cases hres : top.result <;> rw [hres] at hw <;> (split <;> exact hw.ok)

end TopLevel

/-! ### The transaction and the system calls -/

theorem ok_settleSelfDestructs {X : Address → Prop} {rules : ForkRules} (hsg : rules.stateGas = none)
    (l : List Address) {st : State} (h : StateOk X st) :
    StateOk X (settleSelfDestructs rules l st) := by
  simp only [settleSelfDestructs, hsg]
  exact ok_foldl_destroy l h

theorem Transaction.prepare_ok {X : Address → Prop} {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : StateOk X state) (hr : Rules block.rules)
    (hmax : (state.get admitted.sender).nonce ≠ UInt64.max)
    (hp : Transaction.prepare block state admitted tx = .ok prepared) :
    TopLevel.InputOk X prepared.input := by
  unfold Transaction.prepare at hp
  obtain ⟨st, hst, hp⟩ := Except.bind_eq_ok hp
  have hst' : StateOk X st :=
    (inv_subtractBalance (inv_incrementNonce h.inv _ hmax) (Option.toExcept_eq_ok hst)).ok
  cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp
  · exact ⟨hst', hr, fun hk => by simp at hk⟩
  · exact ⟨hst', hr, fun _ => ⟨rfl, rfl⟩⟩

theorem Transaction.settle_ok {X : Address → Prop} {admitted : Transaction.Admitted}
    {prepared : Transaction.Prepared} {tx : Jaune.Transaction} {index : Nat} {run : TopLevel.Result}
    (h : StateOk X (run.settlement prepared.input).state)
    (hr : Rules prepared.input.message.context.block.rules) {p}
    (hp : Transaction.settle admitted prepared tx index run = .ok p) : StateOk X p.1.state := by
  unfold Transaction.settle at hp
  obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  exact ok_sweep _ _ (ok_settleSelfDestructs hr.2 _ (ok_addBalance (ok_addBalance h _ _) _ _))

/-- **A transaction keeps both invariants.** -/
theorem Transaction.run_ok {X : Address → Prop} {block : BlockContext} {state : State}
    (h : StateOk X state) (hr : Rules block.rules) {bout : BlockOutput} {tx : Jaune.Transaction}
    {index : Nat} {p} (hp : Transaction.run block state bout tx index = .ok p) :
    StateOk X p.1.state := by
  unfold Transaction.run at hp
  obtain ⟨admitted, hadm, hp⟩ := Except.bind_eq_ok hp
  obtain ⟨prepared, hprepared, hp⟩ := Except.bind_eq_ok hp
  obtain ⟨run, hrun, hp⟩ := Except.bind_eq_ok hp
  obtain ⟨hn, hnm, _⟩ := Dreggference.Evm.TxEnvelope.admitted_facts hr.2 hadm
  have hi := Transaction.prepare_ok h hr (by rw [hn]; exact hnm) hprepared
  exact Transaction.settle_ok (TopLevel.run_ok hi (Except.mapError_eq_ok_iff.mp hrun)) hi.2.1 hp

/-- A protocol system call on the target's own code keeps both invariants. -/
theorem SystemCall.run_ok {X : Address → Prop} {block : BlockContext} {state : State}
    (h : StateOk X state) (hr : Rules block.rules) {target : Address} {code : ByteArray}
    (hc : code = state.getCode target) {data : Bytes} {run : SystemCall.Result}
    (hp : SystemCall.run block state target code data = .ok run) :
    StateOk X run.settlement.state := by
  unfold SystemCall.run at hp
  obtain ⟨message, hm, hp⟩ := Except.bind_eq_ok hp
  obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  exact TopLevel.run_ok ⟨h, hr, fun _ => ⟨rfl, hc⟩⟩ hm

theorem SystemCall.runChecked_ok {X : Address → Prop} {block : BlockContext} {state : State}
    (h : StateOk X state) (hr : Rules block.rules) {target : Address} {data : Bytes}
    {run : SystemCall.Result} (hp : SystemCall.runChecked block state target data = .ok run) :
    StateOk X run.settlement.state := by
  unfold SystemCall.runChecked at hp
  dsimp only at hp
  split at hp
  · obtain ⟨u, hu, hp⟩ := Except.bind_eq_ok hp
    nomatch hu
  · obtain ⟨q, hq, hp⟩ := Except.bind_eq_ok hp
    split at hp
    · nomatch hp
    · cases hp
      exact SystemCall.run_ok h hr rfl (Except.mapError_eq_ok_iff.mp hq)

/-! ### The body -/

theorem ok_processWithdrawals {X : Address → Prop} (ws : List Withdrawal) {st : State}
    (h : StateOk X st) : StateOk X (processWithdrawalsState st ws) := by
  unfold processWithdrawalsState
  induction ws generalizing st with
  | nil => exact h
  | cons w ws ih => simp only [List.foldl_cons]; exact ih (ok_addBalance h _ _)

theorem ok_creditAll {X : Address → Prop} (credits : List (Address × Nat)) {st : State}
    (h : StateOk X st) : StateOk X (creditAll credits st) := by
  unfold creditAll
  induction credits generalizing st with
  | nil => exact h
  | cons c cs ih => simp only [List.foldl_cons]; exact ih (ok_addBalance h _ _)

/-- **One body operation keeps both invariants.** -/
theorem Body.stepRecorded_ok {X : Address → Prop} {block : BlockContext} (hr : Rules block.rules)
    {p : Jaune.Body.Prefix} (hp : StateOk X p.state) {op : BodyOperation}
    {r : Body.OperationResult} {q : Jaune.Body.Prefix}
    (hs : Body.stepRecorded block p op = .ok (r, q)) : StateOk X q.state := by
  cases op with
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    obtain ⟨d, _, hs⟩ := Except.bind_eq_ok hs
    obtain ⟨run, hrun, hs⟩ := Except.bind_eq_ok hs
    cases hs
    exact SystemCall.run_ok hp hr rfl (Except.mapError_eq_ok_iff.mp hrun)
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    obtain ⟨⟨run, bout⟩, ht, hs⟩ := Except.bind_eq_ok hs
    cases hs
    exact Transaction.run_ok hp hr ht
  | withdrawals ws index =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    cases hs
    exact ok_processWithdrawals ws hp
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
    cases hs
    exact hp
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    obtain ⟨run, hrun, hs⟩ := Except.bind_eq_ok hs
    cases hs
    exact SystemCall.runChecked_ok hp hr hrun
  | rewards coinbase minerReward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    cases hs
    exact ok_creditAll credits (ok_addBalance hp _ _)
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    cases hs
    exact hp
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at hs
    obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
    cases hs
    exact hp

/-- **`Body.step` keeps both invariants**, on every fork from Paris on without state gas. -/
theorem Body.step_ok {X : Address → Prop} {block : BlockContext} (hr : Rules block.rules)
    {p : Jaune.Body.Prefix} (hp : StateOk X p.state) {op : BodyOperation} {q : Jaune.Body.Prefix}
    (hs : Body.step block p op = .ok q) : StateOk X q.state := by
  rw [← Body.stepRecorded_next] at hs
  cases hrec : Body.stepRecorded block p op with
  | error => rw [hrec] at hs; cases hs
  | ok pair =>
    rw [hrec] at hs
    cases hs
    exact Body.stepRecorded_ok hr hp hrec

theorem Body.fold_ok {X : Address → Prop} {block : BlockContext} (hr : Rules block.rules) :
    ∀ (ops : List BodyOperation) {p : Jaune.Body.Prefix}, StateOk X p.state →
      ∀ {q : Jaune.Body.Prefix}, ops.foldlM (Body.step block) p = .ok q → StateOk X q.state
  | [], _, hp, _, hf => by cases hf; exact hp
  | op :: ops, p, hp, q, hf => by
    rw [List.foldlM_cons] at hf
    obtain ⟨p', hs, hf⟩ := Except.bind_eq_ok hf
    exact Body.fold_ok hr ops (Body.step_ok hr hp hs) hf

#assert_std_axioms Body.step_ok
#assert_std_axioms Body.fold_ok

end Dreggference.Evm.StateInv
