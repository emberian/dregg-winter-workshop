-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.BlockLog

/-!
# A set-code transaction whose authorizations all skip

A set-code transaction (EIP-7702) runs Jaune's `TopLevel.authorizationLoop` over its
authorization tuples before its top-level frame. Each tuple is skipped when its chain id is
neither the block's nor zero, its nonce is `2^64 − 1`, or its signature does not recover; else its
authority is recovered and warmed, and the tuple is skipped when the authority's code is neither
empty nor a designator, or its nonce is not the tuple's. A tuple that is not skipped writes a
designator and increments its authority's nonce.

`AuthSkips cid auths ws` says, on published words, that every tuple of `auths` skips: `ws` are the
recovered authorities in order, with their account words, each of which the tuple's nonce or the
authority's code makes skip. `authLoop_skips`: then the loop leaves the world and the refund
alone and warms the authorities (`authWarm`), on every state whose view has those words.

`topRuns_auth`, `topRuns_authDel`: on a fork without state gas and with delegation, an admitted
set-code call to `t` whose tuples all skip runs the same top-level frame as a call with no
authorization list, with the authorities warm (`aentry`, `aframe`; `adentry`, `adframe` when
`t`'s code designates `d`).
-/

namespace Dreggference.Evm.TxAuth
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.StateTrie
set_option autoImplicit false

/-- **Every authorization tuple skips**, on published words: `ws` are the recovered authorities
with their account words. -/
inductive AuthSkips (cid : UInt64) : List Authorization → List (Address × AcctW) → Prop
  | nil : AuthSkips cid [] []
  /-- Skipped before recovery (the chain id, the nonce), or its signature does not recover. -/
  | pass {auth : Authorization} {rest : List Authorization} {ws : List (Address × AcctW)} :
      ((auth.chainId != cid.toU256 && auth.chainId != 0) = true ∨ auth.nonce = UInt64.max ∨
        ∃ d, recoverAuthority auth = .error (.invalidSignature d)) →
      AuthSkips cid rest ws → AuthSkips cid (auth :: rest) ws
  /-- Recovered to `a`, whose words `W` make it skip: its nonce is not the tuple's, or its code
  `C` is neither empty nor a designator. -/
  | read {auth : Authorization} {rest : List Authorization} {ws : List (Address × AcctW)} {a : Address}
      {W : AcctW} :
      (auth.chainId != cid.toU256 && auth.chainId != 0) = false → auth.nonce ≠ UInt64.max →
      recoverAuthority auth = .ok a →
      (W.nonce ≠ auth.nonce.toNat ∨ ∃ C : ByteArray, W.code = kec C.data.toList ∧ ¬ (C.isEmpty = true ∨ isValidDelegation C)) →
      AuthSkips cid rest ws → AuthSkips cid (auth :: rest) ((a, W) :: ws)

/-- The authorities warmed, in order. -/
def authWarm (ws : List Address) (c : Frame.State) : Frame.State :=
  ws.foldl (fun c x => c.addAccessedAddress x) c

theorem authWarm_world : ∀ (ws : List Address) (c : Frame.State), (authWarm ws c).world = c.world
  | [], _ => rfl
  | x :: ws, c => authWarm_world ws (c.addAccessedAddress x)

theorem authWarm_substate : ∀ (ws : List Address) (c : Frame.State),
    (authWarm ws c).substate = { c.substate with accessedAddresses := ws.foldl (·.insert ·) c.substate.accessedAddresses }
  | [], _ => rfl
  | x :: ws, c => by
    rw [authWarm, List.foldl_cons, ← authWarm, authWarm_substate ws]
    rfl

theorem authWarm_eq : ∀ (ws : List Address) (c : Frame.State),
    authWarm ws c = { c with substate := { c.substate with
      accessedAddresses := ws.foldl (·.insert ·) c.substate.accessedAddresses } }
  | [], _ => rfl
  | x :: ws, c => by
    rw [authWarm, List.foldl_cons, ← authWarm, authWarm_eq ws]
    rfl

/-- **The loop when every tuple skips.** Unless Keccak-256 has a collision: for an input whose
block has chain id `cid`, tuples that all skip on the words `ws`, and a checkpoint world whose view
has those words, the loop returns the input with the authorities warm and no refund. -/
theorem authLoop_skips {cid : UInt64} (hc : ¬ Collision) :
    ∀ {auths : List Authorization} {ws : List (Address × AcctW)} (input : TopLevel.Input),
      input.message.context.block.chainId = cid → AuthSkips cid auths ws →
      (∀ e ∈ ws, view input.checkpoint.world.state (.acct e.1) = .acct e.2) →
      TopLevel.authorizationLoop auths input 0 =
        .ok ({ input with checkpoint := authWarm (ws.map Prod.fst) input.checkpoint }, 0)
  | [], _, input, _, .nil, _ => rfl
  | auth :: rest, ws, input, hcid, .pass hs hrest, hv => by
    have hstep : TopLevel.authorizationStep auth input 0 = .ok (input, 0) := by
      unfold TopLevel.authorizationStep
      simp only [hcid]
      rcases hs with h | h | ⟨d, h⟩
      · rw [if_pos h]
      · split <;> first | rfl | rw [if_pos h]
      · split <;> first | rfl | (split <;> first | rfl | rw [h])
    simp only [TopLevel.authorizationLoop, hstep, bind, Except.bind]
    exact authLoop_skips hc input hcid hrest hv
  | auth :: rest, (a, W) :: ws, input, hcid, .read hch hnm hrec hskip hrest, hv => by
    have hW : acctW (input.checkpoint.world.state.get a) = W := by
      have := hv (a, W) (List.mem_cons_self ..); simpa [view] using this
    have hstep : TopLevel.authorizationStep auth input 0 =
        .ok ({ input with checkpoint := input.checkpoint.addAccessedAddress a }, 0) := by
      unfold TopLevel.authorizationStep
      simp only [hcid, hch, Bool.false_eq_true, ite_false, hnm, hrec]
      have hacc : (input.checkpoint.addAccessedAddress a).world.state.get a = input.checkpoint.world.state.get a := rfl
      rcases hskip with hn | ⟨C, hC, hnC⟩
      · have : ((input.checkpoint.addAccessedAddress a).world.state.get a).nonce ≠ auth.nonce := by
          intro h; apply hn; rw [← hW, ← h]; rfl
        split
        · rfl
        · rw [if_pos (by simpa using this)]
      · have hcode : (input.checkpoint.world.state.get a).code = C :=
          code_eq_of_kec (by rw [← hC, ← hW]; rfl) hc
        rw [if_pos (by rw [hacc, hcode]; exact hnC)]
    simp only [TopLevel.authorizationLoop, hstep, bind, Except.bind]
    have := authLoop_skips hc { input with checkpoint := input.checkpoint.addAccessedAddress a } hcid hrest
      (fun e he => hv e (List.mem_cons_of_mem _ he))
    rw [this]
    rfl

#assert_std_axioms authLoop_skips

/-! ## The top-level frame with the authorities warm -/

section
variable (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The warm addresses with the authorities `ws` added. -/
def awarm (t : Address) (ws : List Address) : AddressSet := ws.foldl (·.insert ·) (warmAddresses block a tx t)

/-- The frame state at the target's first instruction, the authorities warm. -/
def aentry (t : Address) (ws : List Address) : Frame.State :=
  { entryState block st a tx t with
    substate := { (entryState block st a tx t).substate with accessedAddresses := awarm block a tx t ws } }

/-- The top-level frame, its checkpoint with the authorities warm. -/
def aframe (t : Address) (ws : List Address) : Frame :=
  ⟨message block st a tx t, authWarm ws (checkpoint block st a tx t)⟩

/-- The frame state at the delegate's first instruction (`t`'s code designates `d`). -/
def adentry (t d : Address) (ws : List Address) : Frame.State :=
  { aentry block st a tx t ws with
    substate := { (aentry block st a tx t ws).substate with accessedAddresses := (awarm block a tx t ws).insert d } }

/-- The top-level frame after the designator is resolved. -/
def adframe (t d : Address) (ws : List Address) : Frame :=
  ⟨{ message block st a tx t with
      context := { (message block st a tx t).context with code := (charged block st a tx).getCode d }
      codeAddress := some d, disablePrecompiles := true },
    (authWarm ws (checkpoint block st a tx t)).addAccessedAddress d⟩

/-- The running frame: the target's code (`none`) or its delegate's (`some d`). -/
def arunning (t : Address) (ws : List Address) : Option Address → Frame.Running
  | none => ⟨0, context block st a tx t, aentry block st a tx t ws⟩
  | some d => ⟨0, dcontext block st a tx t d, adentry block st a tx t d ws⟩

/-- The frame that settles it. -/
def atop (t : Address) (ws : List Address) : Option Address → Frame
  | none => aframe block st a tx t ws
  | some d => adframe block st a tx t d ws

end

theorem atop_facts (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (ws : List Address) (dl : Option Address) :
    TopFacts block st a tx t (atop block st a tx t ws dl) (charged block st a tx) := by
  cases dl with
  | none => exact ⟨rfl, rfl, rfl, by show (authWarm ws _).world.state = _; rw [authWarm_world]; rfl⟩
  | some d => exact ⟨rfl, rfl, rfl, by show (authWarm ws (checkpoint block st a tx t)).world.state = _; rw [authWarm_world]; rfl⟩

theorem awarm_eq (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (ws : List Address) :
    (authWarm ws (checkpoint block st a tx t)).substate.accessedAddresses = awarm block a tx t ws := by
  rw [authWarm_substate]; rfl

/-- **A call whose authorization tuples all skip runs the frame of a call without them**, with
the authorities warm. On a fork without state gas, for an admitted call to `t` whose tuples all
skip on the words `ws` (`AuthSkips`; none when there are no tuples), on a fork with delegation when
there are tuples, whose code designates `dl` (or nothing), at an address that is not a precompile:
unless Keccak-256 has a collision, the top level runs `arunning` and settles it with `atop`, on
every state whose view after preparation has the authorities' words. -/
theorem topRuns_skips {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address} {dl : Option Address}
    {ws : List (Address × AcctW)} (hc : ¬ Collision)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hsk : AuthSkips block.chainId tx.authorizationList ws)
    (hen : tx.authorizationList ≠ [] → block.rules.delegationEnabled = true)
    (hv : ∀ e ∈ ws, view (charged block st a tx) (.acct e.1) = .acct e.2)
    (hdel : block.rules.delegatedCodeAddress (st.getCode t) = dl) (hpre : ¬ block.rules.isPrecompile t)
    (hadm : Transaction.admit block st bout tx index = .ok a) :
    TopRuns block st a tx t (atop block st a tx t (ws.map Prod.fst) dl) (arunning block st a tx t (ws.map Prod.fst) dl) := by
  -- the loop
  have happ : TopLevel.applyAuthorizations (prepared block st a tx t).input =
      .ok ({ (prepared block st a tx t).input with checkpoint := authWarm (ws.map Prod.fst) (checkpoint block st a tx t) }, 0) := by
    unfold TopLevel.applyAuthorizations
    by_cases hnil : tx.authorizationList = []
    · have hws : ws = [] := by rw [hnil] at hsk; cases hsk; rfl
      subst hws
      simp only [prepared, hnil, List.isEmpty_nil, Bool.or_true, ite_true]
      rfl
    · have hl : (prepared block st a tx t).input.authorizationList.isEmpty = false := by
        simp only [prepared]; exact List.isEmpty_eq_false_iff.mpr hnil
      have hd : (prepared block st a tx t).input.message.context.block.rules.delegationEnabled = true := hen hnil
      rw [if_neg (by simp [hl, hd])]
      rw [show (prepared block st a tx t).input.authorizationList = tx.authorizationList from rfl,
        authLoop_skips hc (prepared block st a tx t).input rfl hsk (fun e he => hv e he)]
      simp only [bind, Except.bind]
      show Except.ok ({ (prepared block st a tx t).input with
          checkpoint := authWarm (ws.map Prod.fst) (checkpoint block st a tx t)
          message.context.code := (authWarm (ws.map Prod.fst) (checkpoint block st a tx t)).world.state.getCode t }, _) = _
      rw [authWarm_world]
      simp only [prepared, message, context, checkpoint_world_state, charged_getCode]
      rfl
  have hprep : TopLevel.prepare (prepared block st a tx t).input =
      .ok (.frame (atop block st a tx t (ws.map Prod.fst) dl).message (atop block st a tx t (ws.map Prod.fst) dl).checkpoint 0) := by
    unfold TopLevel.prepare
    simp only [prepared, message, context, hsg]
    unfold TopLevel.prepareWithoutStateGas
    simp only []
    rw [show (prepared block st a tx t).input = _ from rfl] at happ
    simp only [prepared, message, context] at happ
    rw [happ]
    simp only [bind, Except.bind]
    unfold TopLevel.resolveCodeDelegation
    simp only [hdel]
    cases dl with
    | none => rfl
    | some d => simp only [atop, adframe, message, context, Frame.State.addAccessedAddress, authWarm_world]; rfl
  unfold TopRuns TopLevel.run
  rw [hprep]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hent : enterWith (atop block st a tx t (ws.map Prod.fst) dl) (atop block st a tx t (ws.map Prod.fst) dl).checkpoint =
      .run (arunning block st a tx t (ws.map Prod.fst) dl) := by
    have htr0 := transfer_eq (block := block) (state := st) (tx := tx) t hsg hadm
    cases dl with
    | none =>
      have htr : (aframe block st a tx t (ws.map Prod.fst)).message.transfer
          (aframe block st a tx t (ws.map Prod.fst)).enteredWorld = .ok (entryWorld block st a tx t) := by
        show (message block st a tx t).transfer (authWarm (ws.map Prod.fst) (checkpoint block st a tx t)).world = _
        rw [authWarm_world]; exact htr0
      unfold enterWith
      simp only [atop] at htr ⊢
      rw [htr]
      simp only [arunning, Frame.entered, aframe, authWarm_eq, aentry, awarm, checkpoint, Message.initialCheckpoint,
        message, context, hsg, entryState, Frame.enteredCreatedAccounts, Bool.not_false, Bool.true_and,
        decide_eq_true_eq, hpre, ite_false]
    | some d =>
      have htr : (adframe block st a tx t d (ws.map Prod.fst)).message.transfer
          (adframe block st a tx t d (ws.map Prod.fst)).enteredWorld = .ok (entryWorld block st a tx t) := by
        show (message block st a tx t).transfer (authWarm (ws.map Prod.fst) (checkpoint block st a tx t)).world = _
        rw [authWarm_world]; exact htr0
      unfold enterWith
      simp only [atop] at htr ⊢
      rw [htr]
      have hca : (adframe block st a tx t d (ws.map Prod.fst)).message.codeAddress = some d := rfl
      have hdp : (adframe block st a tx t d (ws.map Prod.fst)).message.disablePrecompiles = true := rfl
      simp only [hca, hdp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      simp only [arunning, Frame.entered, adframe, authWarm_eq, adentry, aentry, awarm, dcontext, checkpoint,
        Message.initialCheckpoint, message, context, hsg, entryState, Frame.enteredCreatedAccounts, charged_getCode,
        Frame.State.addAccessedAddress, Frame.State.withSubstate, Substate.addAccessedAddress]
  have hf : (⟨(atop block st a tx t (ws.map Prod.fst) dl).message, (atop block st a tx t (ws.map Prod.fst) dl).checkpoint⟩ : Frame) =
      atop block st a tx t (ws.map Prod.fst) dl := rfl
  rw [hf, hent]
  show Except.map _ (Except.map _ (Frame.run (arunning block st a tx t (ws.map Prod.fst) dl) >>=
      settle (atop block st a tx t (ws.map Prod.fst) dl))) = Except.map _ (Frame.run (arunning block st a tx t
      (ws.map Prod.fst) dl) >>= settle (atop block st a tx t (ws.map Prod.fst) dl))
  cases (Frame.run (arunning block st a tx t (ws.map Prod.fst) dl) >>= settle (atop block st a tx t (ws.map Prod.fst) dl)) <;> rfl

#assert_std_axioms authWarm_eq atop_facts topRuns_skips

end Dreggference.Evm.TxAuth
