-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeAcc

/-!
# A set-code transaction's authorization tuples

A set-code transaction (EIP-7702) runs Jaune's `TopLevel.authorizationLoop` over its
authorization tuples before its top-level frame. A tuple is skipped when its chain id is neither
the block's nor zero, its nonce is `2^64 − 1`, or its signature does not recover; else its
authority is recovered and warmed, and the tuple is skipped when the authority's code is neither
empty nor a designator, or its nonce is not the tuple's. A tuple that is not skipped applies: it
writes the designator of the tuple's address (no code for the zero address) and increments the
authority's nonce (`Frame.State.writeDelegation`), and adds
`perAuthorizationIntrinsic − perAuthBaseCost` to the authorization refund when the authority is in
the state's map. Under `StateInv.NoEmpty` (no empty account in the map) an authority is in the map
exactly when its words are not the empty account's, so the words decide the refund.

`Auths cid auths ws` says, on published words, what each tuple of `auths` does: `ws` are the
recovered authorities in order (`AuthW`), with their account words when the tuple reads them and,
for a tuple that applies, the address it delegates to. A tuple applies to an authority whose words
are the empty account's (absent from the map: no refund, no storage) or to one the code write does
not momentarily erase. `authAcc ws` are the tuples' accesses on the view: each authority's words
read, and the words `delW` written where the tuple applies.

`authLoop`: unless two of the codes the loop compares with the tuples' words collide (`authCodes`:
each authority's code where its tuple runs, and the code its words publish), on every input whose
checkpoint has no empty account
in its map and whose view replays `authAcc ws`, the loop returns the checkpoint `authApply ws` (the authorities warm, the delegations
written) with the refund `authRefund`, and the view of its world is the replay's.

`topRuns_auth`: on a fork without state gas and with delegation, an admitted set-code call to `t`
runs the top-level frame of a call from the world after the loop (`aframe`, `aentry`; `adframe`,
`adentry` when `t`'s code after the loop designates `d`), with the target's code reloaded from that
world (`actx`, `adctx`: a tuple may apply to the target itself) and the authorization refund
`authR`; for a precompile target, the precompile Jaune runs at entry (`aexit`).
-/

namespace Dreggference.Evm.TxAuth
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.StateTrie Dreggference.Evm.Sym
open Dreggference.Evm.StateInv (NoEmpty ne_writeErase)
set_option autoImplicit false

theorem acctW_of_view {st : State} {x : Address} {W : AcctW} (h : view st (.acct x) = .acct W) :
    acctW (st.get x) = W := by
  simpa [view] using h

/-! ## Tuples on published words -/

/-- The code an applied tuple writes for the address `tgt`: none for the zero address, else the
designator `0xef0100 ‖ tgt` (`Frame.State.writeDelegation`). -/
def desig (tgt : Address) : ByteArray :=
  if tgt = 0 then .empty else (eoaDelegationMarker ++ tgt.toBytes).toByteArray

/-- An authority's words after a tuple delegating to `tgt` applies: the nonce plus one, the
designator's hash. -/
def delW (W : AcctW) (tgt : Address) : AcctW := ⟨W.nonce + 1, W.balance, kec (desig tgt).data.toList⟩

/-- A recovered authority: its words when its tuple reads them, and the address its tuple
delegates to when the tuple applies (`none` when it is skipped). -/
structure AuthW where
  addr : Address
  before : AcctW
  set : Option Address := none
  /-- The authority's code before the tuple, as the tuple's words publish it: the bytes whose
  Keccak-256 is `before`'s code hash. -/
  code : ByteArray := .empty

/-- **What each authorization tuple does**, on published words: `ws` are the recovered authorities
in order. -/
inductive Auths (cid : UInt64) : List Authorization → List AuthW → Prop
  | nil : Auths cid [] []
  /-- Skipped before recovery (the chain id, the nonce), or its signature does not recover. -/
  | pass {auth : Authorization} {rest : List Authorization} {ws : List AuthW} :
      ((auth.chainId != cid.toU256 && auth.chainId != 0) = true ∨ auth.nonce = UInt64.max ∨
        ∃ d, recoverAuthority auth = .error (.invalidSignature d)) →
      Auths cid rest ws → Auths cid (auth :: rest) ws
  /-- Recovered to `a`, whose words `W` and published code `C` make it skip: its nonce is not the
  tuple's, or its code is neither empty nor a designator. -/
  | read {auth : Authorization} {rest : List Authorization} {ws : List AuthW} {a : Address} {W : AcctW}
      {C : ByteArray} :
      (auth.chainId != cid.toU256 && auth.chainId != 0) = false → auth.nonce ≠ UInt64.max →
      recoverAuthority auth = .ok a →
      (W.nonce ≠ auth.nonce.toNat ∨ (W.code = kec C.data.toList ∧ ¬ (C.isEmpty = true ∨ isValidDelegation C))) →
      Auths cid rest ws → Auths cid (auth :: rest) (⟨a, W, none, C⟩ :: ws)
  /-- Recovered to `a`, whose words `W` let it apply: the tuple's nonce, code empty or a
  designator. Either `W` are the empty account's words (the authority is absent from the state's
  map: no refund is paid and it holds no storage), or the code write leaves the account nonempty
  (the tuple's address is not zero, or the account has a nonce or a balance). -/
  | apply {auth : Authorization} {rest : List Authorization} {ws : List AuthW} {a : Address} {W : AcctW}
      {C : ByteArray} :
      (auth.chainId != cid.toU256 && auth.chainId != 0) = false → auth.nonce ≠ UInt64.max →
      recoverAuthority auth = .ok a → W.nonce = auth.nonce.toNat →
      (W.code = kec C.data.toList ∧ (C.isEmpty = true ∨ isValidDelegation C)) →
      (auth.address ≠ 0 ∨ W.nonce ≠ 0 ∨ W.balance ≠ 0 ∨ W = emptyW) →
      Auths cid rest ws → Auths cid (auth :: rest) (⟨a, W, some auth.address, C⟩ :: ws)

/-- The write of an applied tuple. -/
def AuthW.wr (e : AuthW) : List Acc :=
  match e.set with
  | none => []
  | some tgt => [.wr (.acct e.addr) (.acct (delW e.before tgt))]

/-- The tuples' accesses on the view: each authority's words read, and written where its tuple
applies. -/
def authAcc : List AuthW → List Acc
  | [] => []
  | e :: ws => .rd (.acct e.addr) (.acct e.before) :: (e.wr ++ authAcc ws)

/-- The checkpoint after the loop: each authority warmed, each applied delegation written. -/
def authApply : List AuthW → Frame.State → Frame.State
  | [], c => c
  | e :: ws, c => authApply ws (match e.set with
    | none => c.addAccessedAddress e.addr
    | some tgt => (c.addAccessedAddress e.addr).writeDelegation e.addr tgt)

/-- The codes the loop compares with the tuples' words: at each tuple, the authority's code in the
checkpoint the tuple runs on, and the code the tuple's words publish. -/
def authCodes : List AuthW → Frame.State → List (List UInt8)
  | [], _ => []
  | e :: ws, c => (c.world.state.get e.addr).code.data.toList :: e.code.data.toList ::
    authCodes ws (match e.set with
      | none => c.addAccessedAddress e.addr
      | some tgt => (c.addAccessedAddress e.addr).writeDelegation e.addr tgt)

/-- What one tuple adds to the authorization refund `r`: `perAuthorizationIntrinsic −
perAuthBaseCost` when it applies to an authority whose words are not the empty account's (one in
the state's map, under `NoEmpty`), in words as Jaune adds it. -/
def authAdd (rules : ForkRules) (W : AcctW) (r : U256) : U256 :=
  if W ≠ emptyW then r + (rules.gas.perAuthorizationIntrinsic - Gas.perAuthBaseCost).toU256 else r

/-- The authorization refund from `r`, over the tuples in order. -/
def authRefund (rules : ForkRules) : List AuthW → U256 → U256
  | [], r => r
  | e :: ws, r => authRefund rules ws (if e.set.isSome then authAdd rules e.before r else r)

/-- The authorization refund settlement adds. -/
def authR (rules : ForkRules) (ws : List AuthW) : Nat := (authRefund rules ws 0).toNat

theorem authR_nil (rules : ForkRules) : authR rules [] = 0 := by
  show U256.toNat 0 = 0
  decide

/-- The sender's words after the tuples, from its words `S` before them. -/
def authSnd (snd : Address) : List AuthW → AcctW → AcctW
  | [], S => S
  | e :: ws, S => authSnd snd ws (match e.set with
    | some tgt => if e.addr = snd then delW e.before tgt else S
    | none => S)

/-! ## A delegation write on the view -/

theorem desig_size {tgt : Address} (h : tgt ≠ 0) : (desig tgt).size ≠ 0 := by
  rw [desig, if_neg h]
  show (eoaDelegationMarker ++ tgt.toBytes).length ≠ 0
  simp [eoaDelegationMarker]

/-- The world a delegation write leaves: the code set, then the nonce incremented. -/
theorem writeDelegation_state (c : Frame.State) (x tgt : Address) :
    (c.writeDelegation x tgt).world.state = (c.world.state.setCode x (desig tgt)).incrementNonce x := rfl

theorem get_delegate (st : State) (x tgt b : Address) :
    ((st.setCode x (desig tgt)).incrementNonce x).get b =
      if b = x then ({ ({ st.get x with code := desig tgt } : Account).clearIfEmpty with
        nonce := ({ st.get x with code := desig tgt } : Account).clearIfEmpty.nonce + 1 } : Account).clearIfEmpty
      else st.get b := by
  rw [get_incrementNonce]
  split
  · rename_i h; subst h
    rw [State.setCode, get_writeAccount_erase, if_pos rfl]
  · rw [State.setCode, get_writeAccount_erase, if_neg ‹_›]

/-- A delegation write keeps every balance. -/
theorem balance_delegate (st : State) (x tgt b : Address) :
    ((st.setCode x (desig tgt)).incrementNonce x).balance b = st.balance b := by
  simp only [State.balance, get_delegate]
  split
  · rename_i h; subst h
    unfold Account.clearIfEmpty
    by_cases h1 : ({ st.get b with code := desig tgt } : Account).isEmpty
    · have hb0 : (st.get b).balance = 0 := h1.2.2
      rw [if_pos h1, hb0]
      split <;> rfl
    · rw [if_neg h1]
      split
      · rename_i h2
        have hb0 : (st.get b).balance = 0 := h2.2.2
        rw [hb0]; rfl
      · rfl
  · rfl

/-- **A delegation write on the view**: the authority's words become `delW`, its storage and every
other key stay, when the nonce does not wrap and the code write leaves the account nonempty. -/
theorem view_delegate {st : State} {x tgt : Address} {W : AcctW}
    (hW : view st (.acct x) = .acct W) (hn : W.nonce + 1 < 2 ^ 64)
    (hne : tgt ≠ 0 ∨ W.nonce ≠ 0 ∨ W.balance ≠ 0) :
    view ((st.setCode x (desig tgt)).incrementNonce x) = setV (view st) (.acct x) (.acct (delW W tgt)) := by
  have hW' : acctW (st.get x) = W := acctW_of_view hW
  have h1 : ¬ ({ st.get x with code := desig tgt } : Account).isEmpty := by
    rintro ⟨hs, hn0, hb0⟩
    rcases hne with h | h | h
    · exact desig_size h hs
    · apply h; rw [← hW']; simp only [acctW]; rw [show (st.get x).nonce = 0 from hn0]; rfl
    · apply h; rw [← hW']; simp only [acctW]; rw [show (st.get x).balance = 0 from hb0]; rfl
  have hnat : (st.get x).nonce.toNat + 1 < 2 ^ 64 := by
    have : (st.get x).nonce.toNat = W.nonce := by rw [← hW']; rfl
    omega
  have hsucc : ((st.get x).nonce + 1).toNat = (st.get x).nonce.toNat + 1 := by
    rw [UInt64.toNat_add]
    have h1' : (1 : UInt64).toNat = 1 := rfl
    rw [h1', Nat.mod_eq_of_lt hnat]
  have h2 : ¬ ({ st.get x with code := desig tgt, nonce := (st.get x).nonce + 1 } : Account).isEmpty := by
    rintro ⟨_, hn0, _⟩
    have := congrArg UInt64.toNat hn0
    rw [hsucc] at this
    exact absurd this (by simp)
  have hget : ((st.setCode x (desig tgt)).incrementNonce x).get x =
      { st.get x with code := desig tgt, nonce := (st.get x).nonce + 1 } := by
    rw [get_delegate, if_pos rfl, clearIfEmpty_of_not_isEmpty h1]
    exact clearIfEmpty_of_not_isEmpty h2
  funext k
  cases k with
  | acct y =>
    by_cases hy : y = x
    · subst hy
      simp only [view, setV, ite_true, hget, Val.acct.injEq]
      rw [← hW']
      simp only [acctW, delW, AcctW.mk.injEq, hsucc, and_self]
    · have : ¬ (Key.acct y = Key.acct x) := fun h => hy (by cases h; rfl)
      simp only [view, setV, this, ite_false, get_delegate, hy]
  | slot y k =>
    have : ¬ (Key.slot y k = Key.acct x) := fun h => by cases h
    by_cases hy : y = x
    · subst hy; simp only [view, setV, this, ite_false, hget]
    · simp only [view, setV, this, ite_false, get_delegate, hy]

theorem storage_clearIfEmpty {x : Account} (h : x.storage = Account.nil.storage) :
    x.clearIfEmpty.storage = Account.nil.storage := by
  unfold Account.clearIfEmpty; split
  · rfl
  · exact h

/-- **A delegation write to an absent authority on the view**: its words become `delW` of the
empty account's, and no other key changes (it held no storage and holds none). -/
theorem view_delegate_nil {st : State} {x tgt : Address} (hnil : st.get x = .nil) :
    view ((st.setCode x (desig tgt)).incrementNonce x) = setV (view st) (.acct x) (.acct (delW emptyW tgt)) := by
  have hs : (((st.setCode x (desig tgt)).incrementNonce x).get x).storage = Account.nil.storage := by
    rw [get_delegate, if_pos rfl]
    apply storage_clearIfEmpty
    show ({ st.get x with code := desig tgt } : Account).clearIfEmpty.storage = _
    apply storage_clearIfEmpty
    rw [hnil]
  have hw : acctW (((st.setCode x (desig tgt)).incrementNonce x).get x) = delW emptyW tgt := by
    rw [get_delegate, if_pos rfl]
    simp only [acctW, delW, emptyW, Account.clearIfEmpty_nonce, Account.clearIfEmpty_balance,
      Account.clearIfEmpty_code, hnil]
    rfl
  funext k
  cases k with
  | acct y =>
    by_cases hy : y = x
    · subst hy
      simp only [view, setV, ite_true]
      rw [hw]
    · have : ¬ (Key.acct y = Key.acct x) := fun h => hy (by cases h; rfl)
      simp only [view, setV, this, ite_false, get_delegate, hy]
  | slot y k =>
    have : ¬ (Key.slot y k = Key.acct x) := fun h => by cases h
    by_cases hy : y = x
    · subst hy
      simp only [view, setV, this, ite_false]
      rw [hs, hnil]
    · simp only [view, setV, this, ite_false, get_delegate, hy]

/-- A delegation write keeps `NoEmpty`. -/
theorem noEmpty_delegate {st : State} (h : NoEmpty st) (x tgt : Address) :
    NoEmpty ((st.setCode x (desig tgt)).incrementNonce x) :=
  ne_writeErase (ne_writeErase h x _) x _

/-- Preparation keeps `NoEmpty`. -/
theorem noEmpty_charged {block : BlockContext} {st : State} {a : Transaction.Admitted}
    {tx : Jaune.Transaction} (h : NoEmpty st) : NoEmpty (charged block st a tx) := by
  unfold charged State.setBalance
  exact ne_writeErase (ne_writeErase h a.sender (fun ac => {ac with nonce := ac.nonce + 1})) a.sender _

/-! ## The loop -/

theorem authApply_eq : ∀ (ws : List AuthW) (c : Frame.State),
    authApply ws c = { c with world := (authApply ws c).world, substate := { c.substate with
      accessedAddresses := (ws.map AuthW.addr).foldl (·.insert ·) c.substate.accessedAddresses } }
  | [], c => rfl
  | e :: ws, c => by
    simp only [authApply, List.map_cons, List.foldl_cons]
    cases e.set with
    | none => rw [authApply_eq ws]; rfl
    | some tgt => rw [authApply_eq ws]; rfl

theorem authApply_balance : ∀ (ws : List AuthW) (c : Frame.State) (x : Address),
    (authApply ws c).world.state.balance x = c.world.state.balance x
  | [], _, _ => rfl
  | e :: ws, c, x => by
    simp only [authApply]
    rw [authApply_balance ws _ x]
    cases e.set with
    | none => rfl
    | some tgt => exact balance_delegate _ _ _ _

theorem authRefund_cons (rules : ForkRules) (e : AuthW) (ws : List AuthW) (r : U256) :
    authRefund rules (e :: ws) r = authRefund rules ws (if e.set.isSome then authAdd rules e.before r else r) := rfl

theorem authRefund_apply (rules : ForkRules) (a : Address) (W : AcctW) (x : Address) (C : ByteArray)
    (ws : List AuthW) (r : U256) :
    authRefund rules (⟨a, W, some x, C⟩ :: ws) r = authRefund rules ws (authAdd rules W r) := by
  rw [authRefund_cons, if_pos (show (AuthW.set ⟨a, W, some x, C⟩).isSome = true from rfl)]

theorem authApply_apply (a : Address) (W : AcctW) (x : Address) (C : ByteArray) (ws : List AuthW) (c : Frame.State) :
    authApply (⟨a, W, some x, C⟩ :: ws) c = authApply ws ((c.addAccessedAddress a).writeDelegation a x) := rfl

theorem nonce_lt {n : UInt64} (hnm : n ≠ UInt64.max) : n.toNat + 1 < 2 ^ 64 := by
  have h1 := n.toNat_lt_size
  have h2 : n.toNat ≠ 2 ^ 64 - 1 := fun h => hnm (UInt64.toNat_inj.mp (by rw [h]; rfl))
  have h6 : UInt64.size = 2 ^ 64 := rfl
  omega

theorem step_apply {cid : UInt64} {auth : Authorization} {input : TopLevel.Input}
    {r0 : U256} {a : Address} {W : AcctW} {C : ByteArray}
    (hc : ¬ Clash [(input.checkpoint.world.state.get a).code.data.toList, C.data.toList])
    (hcid : input.message.context.block.chainId = cid)
    (hch : (auth.chainId != cid.toU256 && auth.chainId != 0) = false) (hnm : auth.nonce ≠ UInt64.max)
    (hrec : recoverAuthority auth = .ok a) (hW : acctW (input.checkpoint.world.state.get a) = W)
    (hex : AccountExists input.checkpoint.world.state a ↔ W ≠ emptyW) (hWn : W.nonce = auth.nonce.toNat)
    (hCok : C.isEmpty = true ∨ isValidDelegation C) (hC : W.code = kec C.data.toList) :
    TopLevel.authorizationStep auth input r0 =
      .ok ({ input with checkpoint := (input.checkpoint.addAccessedAddress a).writeDelegation a auth.address },
        authAdd input.message.context.block.rules W r0) := by
  have hcodeA : (input.checkpoint.world.state.get a).code = C :=
    code_eq_of_kec (by rw [← hC, ← hW]; rfl) hc
  have hnonce : (input.checkpoint.world.state.get a).nonce = auth.nonce := by
    apply UInt64.toNat_inj.mp; rw [← hWn, ← hW]; rfl
  unfold TopLevel.authorizationStep
  simp only [hcid, hch, Bool.false_eq_true, ite_false, hnm, hrec]
  have hacc : (input.checkpoint.addAccessedAddress a).world.state.get a = input.checkpoint.world.state.get a := rfl
  rw [if_neg (by rw [hacc, hcodeA]; exact not_not.mpr hCok)]
  rw [if_neg (by rw [hacc, hnonce]; simp)]
  unfold authAdd
  by_cases hWe : W ≠ emptyW
  · rw [if_pos (show AccountExists (input.checkpoint.addAccessedAddress a).world.state a from hex.mpr hWe),
      if_pos hWe]
  · rw [if_neg (show ¬ AccountExists (input.checkpoint.addAccessedAddress a).world.state a from
      fun h => hWe (hex.mp h)), if_neg hWe]

/-- **The authorization loop on the view.** Unless two of the codes the loop compares with the
tuples' words collide (`authCodes`, among `Q`): for an input whose block has chain id `cid`, tuples doing as `ws` says (`Auths`), and a checkpoint with no empty
account in its state's map (`NoEmpty`, which the block keeps between operations and preparation
keeps: `noEmpty_charged`) whose view replays the tuples' accesses `authAcc ws` to `g`, the loop
returns the checkpoint `authApply ws` with the
refund `authRefund` added, and the view of its world is `g`. -/
theorem authLoop {cid : UInt64} {Q : List (List UInt8)} (nb : ¬ Clash Q) (h0 : ([] : List UInt8) ∈ Q)
    {auths : List Authorization} {ws : List AuthW}
    (hsk : Auths cid auths ws) : ∀ (input : TopLevel.Input) (r0 : U256) (g : Key → Val),
      input.message.context.block.chainId = cid → NoEmpty input.checkpoint.world.state →
      Acc.steps (view input.checkpoint.world.state) (authAcc ws) = some g →
      (∀ x ∈ authCodes ws input.checkpoint, x ∈ Q) →
      TopLevel.authorizationLoop auths input r0 =
        .ok ({ input with checkpoint := authApply ws input.checkpoint },
          authRefund input.message.context.block.rules ws r0) ∧
      view (authApply ws input.checkpoint).world.state = g := by
  induction hsk with
  | nil => intro input r0 g _ _ hs _; exact ⟨rfl, (steps_nil hs).symm⟩
  | @pass auth rest ws hs hrest ih =>
    intro input r0 g hcid hI hv hq
    have hstep : TopLevel.authorizationStep auth input r0 = .ok (input, r0) := by
      unfold TopLevel.authorizationStep
      simp only [hcid]
      rcases hs with h | h | ⟨d, h⟩
      · rw [if_pos h]
      · split <;> first | rfl | rw [if_pos h]
      · split <;> first | rfl | (split <;> first | rfl | rw [h])
    simp only [TopLevel.authorizationLoop, hstep, bind, Except.bind]
    exact ih input r0 g hcid hI hv hq
  | @read auth rest ws a W C hch hnm hrec hskip hrest ih =>
    intro input r0 g hcid hI hv hq
    simp only [authCodes] at hq
    have hcC : ¬ Clash [(input.checkpoint.world.state.get a).code.data.toList, C.data.toList] :=
      noPair nb (hq _ (List.mem_cons_self ..)) (hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    obtain ⟨hva, hv'⟩ := steps_rd hv
    have hW : acctW (input.checkpoint.world.state.get a) = W := acctW_of_view hva
    have hstep : TopLevel.authorizationStep auth input r0 =
        .ok ({ input with checkpoint := input.checkpoint.addAccessedAddress a }, r0) := by
      unfold TopLevel.authorizationStep
      simp only [hcid, hch, Bool.false_eq_true, ite_false, hnm, hrec]
      have hacc : (input.checkpoint.addAccessedAddress a).world.state.get a = input.checkpoint.world.state.get a := rfl
      rcases hskip with hn | ⟨hC, hnC⟩
      · have : ((input.checkpoint.addAccessedAddress a).world.state.get a).nonce ≠ auth.nonce := by
          intro h; apply hn; rw [← hW, ← h]; rfl
        split
        · rfl
        · rw [if_pos (by simpa using this)]
      · have hcode : (input.checkpoint.world.state.get a).code = C :=
          code_eq_of_kec (by rw [← hC, ← hW]; rfl) hcC
        rw [if_pos (by rw [hacc, hcode]; exact hnC)]
    simp only [TopLevel.authorizationLoop, hstep, bind, Except.bind]
    exact ih { input with checkpoint := input.checkpoint.addAccessedAddress a } r0 g hcid hI hv'
      (fun x hx => hq x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  | @apply auth rest ws a W C hch hnm hrec hWn hcode hne hrest ih =>
    intro input r0 g hcid hI hv hq
    simp only [authCodes] at hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hcC : ¬ Clash [(input.checkpoint.world.state.get a).code.data.toList, C.data.toList] :=
      noPair nb hq1 (hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hc0 : ¬ Clash [(input.checkpoint.world.state.get a).code.data.toList, []] := noPair nb hq1 h0
    obtain ⟨hva, hv'⟩ := steps_rd hv
    simp only [AuthW.wr, List.cons_append, List.nil_append] at hv'
    rw [steps_wr] at hv'
    have hW : acctW (input.checkpoint.world.state.get a) = W := acctW_of_view hva
    obtain ⟨hC, hCok⟩ := hcode
    have hex : AccountExists input.checkpoint.world.state a ↔ W ≠ emptyW := by
      rw [StateInv.NoEmpty.exists_iff hI a, acctW_empty_iff hc0, hW]
    have hstep := step_apply (r0 := r0) hcC hcid hch hnm hrec hW hex hWn hCok hC
    have hn : W.nonce + 1 < 2 ^ 64 := by rw [hWn]; exact nonce_lt hnm
    have hview : view ((input.checkpoint.addAccessedAddress a).writeDelegation a auth.address).world.state =
        setV (view input.checkpoint.world.state) (.acct a) (.acct (delW W auth.address)) := by
      rw [writeDelegation_state]
      by_cases hWe : W = emptyW
      · have hemp : (input.checkpoint.world.state.get a).isEmpty := (acctW_empty_iff hc0).mpr (hW.trans hWe)
        rw [hWe]
        exact view_delegate_nil (StateInv.NoEmpty.storage_of_empty hI hemp)
      · refine view_delegate hva hn ?_
        rw [hWn] at hne ⊢
        rcases hne with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact absurd h hWe
    simp only [TopLevel.authorizationLoop, hstep, bind, Except.bind]
    rw [authRefund_apply, authApply_apply]
    exact ih { input with checkpoint := (input.checkpoint.addAccessedAddress a).writeDelegation a auth.address }
      _ g hcid (by rw [writeDelegation_state]; exact noEmpty_delegate hI a auth.address) (by
        show Acc.steps (view ((input.checkpoint.addAccessedAddress a).writeDelegation a auth.address).world.state) _ = _
        rw [hview]; exact hv') (fun x hx => hq x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

#assert_std_axioms view_delegate authApply_balance authLoop

/-! ## The accesses' replay, for the sender -/

theorem steps_authSnd {snd : Address} : ∀ (ws : List AuthW) (f g : Key → Val) (S : AcctW),
    f (.acct snd) = .acct S → Acc.steps f (authAcc ws) = some g → g (.acct snd) = .acct (authSnd snd ws S)
  | [], f, g, S, h, hs => by rw [steps_nil hs]; exact h
  | e :: ws, f, g, S, h, hs => by
    obtain ⟨he, hs'⟩ := steps_rd hs
    simp only [authSnd]
    cases hset : e.set with
    | none =>
      simp only [authAcc, AuthW.wr, hset, List.nil_append] at hs'
      exact steps_authSnd ws f g S h hs'
    | some tgt =>
      simp only [AuthW.wr, hset, List.cons_append, List.nil_append] at hs'
      rw [steps_wr] at hs'
      refine steps_authSnd ws _ g _ ?_ hs'
      dsimp only
      by_cases hx : e.addr = snd
      · rw [if_pos hx]; subst hx; simp [setV]
      · rw [if_neg hx]
        have : ¬ (Key.acct snd = Key.acct e.addr) := fun h' => hx (by cases h'; rfl)
        simp only [setV, this, ite_false]; exact h

theorem authSnd_nonce {snd : Address} : ∀ (ws : List AuthW) (S : AcctW), S.nonce ≠ 0 → (authSnd snd ws S).nonce ≠ 0
  | [], _, h => h
  | e :: ws, S, h => by
    simp only [authSnd]
    apply authSnd_nonce ws
    cases e.set with
    | none => exact h
    | some tgt =>
      show (if e.addr = snd then delW e.before tgt else S).nonce ≠ 0
      split
      · simp [delW]
      · exact h

/-! ## The top-level frame after the loop -/

/-- The world after the value moved from the sender to `t`. -/
def xferWorld (a : Transaction.Admitted) (tx : Jaune.Transaction) (t : Address) (w : World) : World :=
  if tx.value.toU256 ≠ 0 then ((w.subtractBalance a.sender tx.value.toU256).getD w).addBalance t tx.value.toU256
  else w

/-- The value transfer at the frame's entry succeeds on a world whose sender has the balance it
has after preparation. -/
theorem transfer_bal {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} (t : Address)
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (w : World) (hw : w.state.balance a.sender = (charged block st a tx).balance a.sender) :
    (message block st a tx t).transfer w = .ok (xferWorld a tx t w) := by
  have hb := charged_balance_sender hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hv := value_lt hsg hadm
  unfold Message.transfer xferWorld
  simp only [message, context, true_and]
  split
  · rename_i hne
    have hsub : w.state.subtractBalance a.sender tx.value.toU256 =
        some (w.state.setBalance a.sender (w.state.balance a.sender - tx.value.toU256)) := by
      unfold State.subtractBalance
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      rw [hw, State.balance, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt hv, hb]
      omega
    simp only [World.subtractBalance, hsub, bind, Option.bind, Option.getD, if_pos hne]
  · rfl

section
variable (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The checkpoint after the loop. -/
def acp (t : Address) (ws : List AuthW) : Frame.State := authApply ws (checkpoint block st a tx t)

/-- The world the frame starts on: the value moved on the world after the loop. -/
def aworld (t : Address) (ws : List AuthW) : World := xferWorld a tx t (acp block st a tx t ws).world

/-- The warm addresses with the authorities `ws` added. -/
def awarm (t : Address) (ws : List AuthW) : AddressSet :=
  (ws.map AuthW.addr).foldl (·.insert ·) (warmAddresses block a tx t)

/-- The frame state at the target's first instruction, after the loop. -/
def aentry (t : Address) (ws : List AuthW) : Frame.State :=
  { entryState block st a tx t with
    world := aworld block st a tx t ws
    substate := { (entryState block st a tx t).substate with accessedAddresses := awarm block a tx t ws } }

/-- The top-level call context after the loop: the target's code reloaded from the world after
it (`TopLevel.applyAuthorizations`), which a tuple applied to the target changes. -/
def actx (t : Address) (ws : List AuthW) : CallContext :=
  { context block st a tx t with code := (acp block st a tx t ws).world.state.getCode t }

/-- The top-level message after the loop. -/
def amsg (t : Address) (ws : List AuthW) : Message := { message block st a tx t with context := actx block st a tx t ws }

/-- The top-level frame, its checkpoint the world after the loop. -/
def aframe (t : Address) (ws : List AuthW) : Frame :=
  ⟨amsg block st a tx t ws, acp block st a tx t ws⟩

/-- The frame state at the delegate's first instruction (`t`'s code designates `d`). -/
def adentry (t d : Address) (ws : List AuthW) : Frame.State :=
  { aentry block st a tx t ws with
    substate := { (aentry block st a tx t ws).substate with accessedAddresses := (awarm block a tx t ws).insert d } }

/-- The call context running the delegate `d`'s code, read from the world after the loop. -/
def adctx (t d : Address) (ws : List AuthW) : CallContext :=
  { context block st a tx t with code := (acp block st a tx t ws).world.state.getCode d }

/-- The top-level frame after the designator is resolved. -/
def adframe (t d : Address) (ws : List AuthW) : Frame :=
  ⟨{ message block st a tx t with
      context := adctx block st a tx t d ws
      codeAddress := some d, disablePrecompiles := true },
    (acp block st a tx t ws).addAccessedAddress d⟩

/-- The running frame: the target's code (`none`) or its delegate's (`some d`). -/
def arunning (t : Address) (ws : List AuthW) : Option Address → Frame.Running
  | none => ⟨0, actx block st a tx t ws, aentry block st a tx t ws⟩
  | some d => ⟨0, adctx block st a tx t d ws, adentry block st a tx t d ws⟩

/-- The frame that settles it. -/
def atop (t : Address) (ws : List AuthW) : Option Address → Frame
  | none => aframe block st a tx t ws
  | some d => adframe block st a tx t d ws

end

/-- How the top-level frame exits: its code runs (`Frame.run`), or, for a precompile target
(`pc`), Jaune runs the precompile at entry (`enterWith`, `runPrecompile`). -/
def aexit (t : Address) : Bool → Frame.Running → Except Fault Frame.Exit
  | false, r => Frame.run r
  | true, r => runPrecompile r t

/-- The running frame the top level keeps: none for a precompile. -/
def aroot : Bool → Frame.Running → Option Frame.Running
  | false, r => some r
  | true, _ => none

/-- What entering the top-level frame gives. -/
def aentryRes (t : Address) (pc : Bool) (r : Frame.Running) (f : Frame) : Frame.Entry :=
  match pc with
  | false => .run r
  | true => .done (runPrecompile r t >>= settle f)

/-- Without tuples the reloaded code is the target's code: preparation changes no code. -/
theorem amsg_nil (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) : amsg block st a tx t [] = message block st a tx t := by
  simp only [amsg, actx, acp, authApply, checkpoint_world_state, charged_getCode]; rfl

/-- Without tuples the running frame is `⟨0, context, entryState⟩`. -/
theorem arunning_nil (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) : arunning block st a tx t [] none = ⟨0, context block st a tx t, entryState block st a tx t⟩ := by
  simp only [arunning, actx, acp, authApply, checkpoint_world_state, charged_getCode]; rfl

theorem atop_facts (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (ws : List AuthW) (dl : Option Address) :
    TopFacts block st a tx t (atop block st a tx t ws dl) (acp block st a tx t ws).world.state := by
  cases dl with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some d => exact ⟨rfl, rfl, rfl, rfl⟩

/-- The world the frame starts on, for either code. -/
theorem arunning_world (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (ws : List AuthW) (dl : Option Address) :
    (arunning block st a tx t ws dl).state.world = aworld block st a tx t ws := by
  cases dl <;> rfl

/-- **A set-code call runs the frame of a call from the world after its authorizations.** On a
fork without state gas, for an admitted call to `t` whose tuples do as `ws` says (`Auths`; none
when there are no tuples), on a fork with delegation when there are tuples, whose code designates
`dl` (or nothing) after the tuples, with `pc` saying whether the target is a precompile Jaune
runs at entry: unless two of the codes the tuples' loop compares with their words collide
(`authCodes` on the checkpoint after preparation, among `Q`), on every state with no empty account in its map
(`NoEmpty`, from the block's invariant) whose view after preparation
replays the tuples' accesses, the top level runs `arunning` (or the precompile on it) and settles
it with `atop`, with the authorization refund `authR`. -/
theorem topRuns_auth {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address} {dl : Option Address}
    {ws : List AuthW} {g : Key → Val} {Q : List (List UInt8)} (nb : ¬ Clash Q) (h0 : ([] : List UInt8) ∈ Q)
    (hq : ∀ x ∈ authCodes ws (prepared block st a tx t).input.checkpoint, x ∈ Q) (hI : NoEmpty st)
    (hsg : block.rules.stateGas = none)
    (hsk : Auths block.chainId tx.authorizationList ws)
    (hen : tx.authorizationList ≠ [] → block.rules.delegationEnabled = true)
    (hv : Acc.steps (view (charged block st a tx)) (authAcc ws) = some g)
    (hdel : block.rules.delegatedCodeAddress ((acp block st a tx t ws).world.state.getCode t) = dl) {pc : Bool}
    (hpc : pc = true ↔ dl = none ∧ block.rules.isPrecompile t)
    (hadm : Transaction.admit block st bout tx index = .ok a) :
    TopRuns (prepared block st a tx t) (atop block st a tx t ws dl) (aexit t pc (arunning block st a tx t ws dl))
      (aroot pc (arunning block st a tx t ws dl)) (authR block.rules ws) := by
  -- the loop
  have happ : TopLevel.applyAuthorizations (prepared block st a tx t).input =
      .ok ({ (prepared block st a tx t).input with
              checkpoint := acp block st a tx t ws
              message := amsg block st a tx t ws }, authR block.rules ws) := by
    unfold TopLevel.applyAuthorizations
    by_cases hnil : tx.authorizationList = []
    · have hws : ws = [] := by rw [hnil] at hsk; cases hsk; rfl
      subst hws
      simp only [prepared, hnil, List.isEmpty_nil, Bool.or_true, ite_true, authR_nil, amsg_nil]
      rfl
    · have hl : (prepared block st a tx t).input.authorizationList.isEmpty = false := by
        simp only [prepared]; exact List.isEmpty_eq_false_iff.mpr hnil
      have hd : (prepared block st a tx t).input.message.context.block.rules.delegationEnabled = true := hen hnil
      rw [if_neg (by simp [hl, hd])]
      rw [show (prepared block st a tx t).input.authorizationList = tx.authorizationList from rfl,
        (authLoop nb h0 hsk (prepared block st a tx t).input 0 g rfl
          (by rw [show (prepared block st a tx t).input.checkpoint.world.state = charged block st a tx from
            checkpoint_world_state ..]; exact noEmpty_charged hI) hv hq).1]
      rfl
  have hprep : TopLevel.prepare (prepared block st a tx t).input =
      .ok (.frame (atop block st a tx t ws dl).message (atop block st a tx t ws dl).checkpoint (authR block.rules ws)) := by
    unfold TopLevel.prepare
    simp only [prepared, message, context, hsg]
    unfold TopLevel.prepareWithoutStateGas
    simp only []
    rw [show (prepared block st a tx t).input = _ from rfl] at happ
    simp only [prepared, message, context] at happ
    rw [happ]
    simp only [bind, Except.bind]
    unfold TopLevel.resolveCodeDelegation
    have hdel' : (amsg block st a tx t ws).context.block.rules.delegatedCodeAddress
        (amsg block st a tx t ws).context.code = dl := hdel
    simp only [hdel']
    cases dl with
    | none => rfl
    | some d => rfl
  unfold TopRuns TopLevel.run
  rw [hprep]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hbal : (acp block st a tx t ws).world.state.balance a.sender = (charged block st a tx).balance a.sender := by
    rw [acp, authApply_balance]; rfl
  have htr0 := transfer_bal (block := block) (st := st) (tx := tx) t hsg hadm _ hbal
  have hacp := authApply_eq ws (checkpoint block st a tx t)
  have hent : enterWith (atop block st a tx t ws dl) (atop block st a tx t ws dl).checkpoint =
      aentryRes t pc (arunning block st a tx t ws dl) (atop block st a tx t ws dl) := by
    cases dl with
    | none =>
      have htr : (aframe block st a tx t ws).message.transfer (aframe block st a tx t ws).enteredWorld =
          .ok (aworld block st a tx t ws) := htr0
      have hE : Frame.entered (aframe block st a tx t ws) (aframe block st a tx t ws).checkpoint
          (aworld block st a tx t ws) = arunning block st a tx t ws none := by
        simp only [arunning, Frame.entered, aframe, aentry, awarm, amsg, message, context]
        rw [acp, hacp]
        simp only [checkpoint, Message.initialCheckpoint, message, context, hsg, entryState,
          Frame.enteredCreatedAccounts]
      unfold enterWith
      simp only [atop] at htr ⊢
      rw [htr]
      dsimp only
      rw [hE]
      have hca : (aframe block st a tx t ws).message.codeAddress = some t := rfl
      have hdp : (aframe block st a tx t ws).message.disablePrecompiles = false := rfl
      have hbk : (aframe block st a tx t ws).message.context.block = block := rfl
      simp only [hca, hdp, hbk, Bool.not_false, Bool.true_and]
      cases pc with
      | false =>
        have hp : ¬ block.rules.isPrecompile t := fun h => by simpa using hpc.mpr ⟨rfl, h⟩
        simp only [hp, decide_false, Bool.false_eq_true, ite_false, aentryRes]
      | true =>
        have hp : block.rules.isPrecompile t := (hpc.mp rfl).2
        simp only [hp, decide_true, ite_true, aentryRes, atop]
    | some d =>
      have hpc' : pc = false := by
        cases pc with
        | false => rfl
        | true => exact absurd (hpc.mp rfl).1 (by simp)
      subst hpc'
      have htr : (adframe block st a tx t d ws).message.transfer (adframe block st a tx t d ws).enteredWorld =
          .ok (aworld block st a tx t ws) := htr0
      unfold enterWith
      simp only [atop] at htr ⊢
      rw [htr]
      have hca : (adframe block st a tx t d ws).message.codeAddress = some d := rfl
      have hdp : (adframe block st a tx t d ws).message.disablePrecompiles = true := rfl
      simp only [hca, hdp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, aentryRes]
      simp only [arunning, Frame.entered, adframe, adentry, aentry, awarm, dcontext,
        Frame.State.addAccessedAddress, Frame.State.withSubstate, Substate.addAccessedAddress]
      rw [acp, hacp]
      simp only [checkpoint, Message.initialCheckpoint, message, context, hsg, entryState,
        Frame.enteredCreatedAccounts, charged_getCode]
  have hf : (⟨(atop block st a tx t ws dl).message, (atop block st a tx t ws dl).checkpoint⟩ : Frame) =
      atop block st a tx t ws dl := rfl
  rw [hf, hent]
  cases pc with
  | false =>
    show Except.map _ (Except.map _ (Frame.run (arunning block st a tx t ws dl) >>=
        settle (atop block st a tx t ws dl))) = Except.map _ (Frame.run (arunning block st a tx t ws dl) >>=
        settle (atop block st a tx t ws dl))
    cases (Frame.run (arunning block st a tx t ws dl) >>= settle (atop block st a tx t ws dl)) <;> rfl
  | true =>
    show Except.map _ (Except.map _ (runPrecompile (arunning block st a tx t ws dl) t >>=
        settle (atop block st a tx t ws dl))) = Except.map _ (runPrecompile (arunning block st a tx t ws dl) t >>=
        settle (atop block st a tx t ws dl))
    cases (runPrecompile (arunning block st a tx t ws dl) t >>= settle (atop block st a tx t ws dl)) <;> rfl

#assert_std_axioms authApply_eq atop_facts topRuns_auth

end Dreggference.Evm.TxAuth
