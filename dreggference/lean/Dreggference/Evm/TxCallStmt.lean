-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxCall
import Dreggference.Evm.TxTreeStmt

/-!
# A contract call's transaction as a block statement: the one-frame case

A frame circuit's statement (`TxCall.FrameRuns`: for every frame state with the target's storage
words `reads`, the frame finishes, writes only the target's storage, as `R.writes`, uses `R.gas`,
adds `R.refund` and appends `R.logs`) is the top-level frame's `TxTreeStmt.RootRuns` for the
accesses `frameAcc`: the target's storage reads, then its writes (`frameRuns_rootRuns`). So
`callStmt` is `TxTreeStmt.rootStmt` of that frame: a block `TxStmt` whose reads and writes are the
net reads and surviving writes of the transaction's accesses (`TxTreeStmt.txAcc`).
-/

namespace Dreggference.Evm.TxCallStmt

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Evm.StateTrie Dreggference.Evm.BlockLog Dreggference.Evm.TxCall Dreggference.Evm.Sym
open Dreggference.Evm.TxEnvelope Dreggference.Evm.TxTreeStmt
open Dreggference.Evm.TxAuth (arunning_nil)
set_option autoImplicit false

/-- The target's storage writes as block entries. -/
def slotWrites (t : Address) (ws : List (U256 × U256)) : List (Key × Val) :=
  ws.map fun (k, v) => (.slot t k, .word v.toNat)

theorem look_acct_slots (t : Address) (ws : List (U256 × U256)) (x : Address) :
    look (slotWrites t ws) (.acct x) = none := by
  induction ws with
  | nil => rfl
  | cons p ws ih => obtain ⟨k, v⟩ := p; simp [slotWrites, look] at ih ⊢; exact ih

theorem look_slot_other (t : Address) (ws : List (U256 × U256)) (x : Address) (y : U256) (hx : x ≠ t) :
    look (slotWrites t ws) (.slot x y) = none := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨k, v⟩ := p
    simp only [slotWrites, List.map_cons, look] at ih ⊢
    rw [ih]
    simp [Ne.symm hx]

/-- The target's storage after the frame's writes, as the block's view reads it. -/
theorem applyPairs_look (t : Address) : ∀ (ws : List (U256 × U256)) (S : U256 → U256) (y : U256),
    (look (slotWrites t ws) (.slot t y)).getD (.word (S y).toNat) = .word (applyPairs ws S y).toNat
  | [], _, _ => rfl
  | (k, v) :: ws, S, y => by
    have ih := applyPairs_look t ws (fun x => if x = k then v else S x) y
    simp only [slotWrites, List.map_cons, look, applyPairs] at ih ⊢
    cases hl : look (List.map (fun (p : U256 × U256) => (Key.slot t p.1, Val.word p.2.toNat)) ws) (.slot t y) with
    | some w =>
      rw [hl] at ih
      simpa using ih
    | none =>
      rw [hl] at ih
      simp only [Option.getD_none] at ih
      by_cases hy : y = k
      · subst hy; simp at ih ⊢; exact ih
      · have : ¬ (Key.slot t k = Key.slot t y) := fun h => hy (by cases h; rfl)
        simp only [Option.none_or, this, if_false, Option.getD_none]
        rw [← ih, if_neg hy]

/-- A frame's accesses when it reads the target's slots `reads` and then writes `ws`, in order. -/
def frameAcc (t : Address) (reads ws : List (U256 × U256)) : List Acc :=
  reads.map (fun r => .rd (.slot t r.1) (.word r.2.toNat)) ++ ws.map (fun w => .wr (.slot t w.1) (.word w.2.toNat))

theorem steps_rds (t : Address) : ∀ (reads : List (U256 × U256)) (f g : Key → Val) (rest : List Acc),
    Acc.steps f (reads.map (fun r => .rd (.slot t r.1) (.word r.2.toNat)) ++ rest) = some g →
      (∀ r ∈ reads, f (.slot t r.1) = .word r.2.toNat) ∧ Acc.steps f rest = some g
  | [], _, _, _, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r :: rs, f, g, rest, h => by
    obtain ⟨h1, h2⟩ := steps_rd h
    obtain ⟨h3, h4⟩ := steps_rds t rs f g rest h2
    refine ⟨fun x hx => ?_, h4⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h3 x hx

theorem steps_wrs (t : Address) : ∀ (ws : List (U256 × U256)) (f : Key → Val),
    Acc.steps f (ws.map (fun w => .wr (.slot t w.1) (.word w.2.toNat))) = some (upd f (slotWrites t ws))
  | [], _ => rfl
  | w :: ws, f => by
    simp only [List.map_cons]
    rw [steps_wr, steps_wrs t ws]
    congr 1
    have h := upd_append f [(Key.slot t w.1, Val.word w.2.toNat)] (slotWrites t ws)
    have h1 := upd_snoc f [] (Key.slot t w.1) (Val.word w.2.toNat)
    simp only [List.nil_append, upd_nil] at h1
    rw [h1] at h
    exact h.symm

/-- **A frame circuit's statement is the top-level frame's `RootRuns`.** For a frame that reads
the target's storage words `reads` and writes `R.writes` (`FrameRuns`), on a fork without state
gas priced by EIP-2929, net-metered with the stipend sentry, with no access-list key of `t`, and
`R.gas` within the gas left after the intrinsic gas: the frame's accesses `frameAcc` replaying
on the entry view to `g`, the frame finishes with the view `g`, `R.gas` used, `R.refund` and
`R.logs`, no self-destruct and nothing for the touched-account sweep.

Who discharges the hypotheses: `hF` the frame's circuit (`TxCallCircuit.FrameCircuit.sound`);
`hsg`, `hpr`, `hnet`, `hsen` the fork; `hwk` the access list (`warmKeys_nil`); `hne` the code;
`hgas` the gas limit against the intrinsic gas, a check on words. -/
theorem frameRuns_rootRuns {block : BlockContext} {tx : Jaune.Transaction} {snd t : Address}
    {code : ByteArray} {reads : List (U256 × U256)} {R : FrameOut}
    (hsg : block.rules.stateGas = none) (hpr : Priced block.rules)
    (hnet : block.rules.sstore.netMetering = true) (hsen : block.rules.sstore.stipendSentry = true)
    (hwk : ∀ k, (t, k) ∉ warmKeys tx) (hne : code.size ≠ 0)
    (hF : FrameRuns t code tx.data snd tx.value.toU256 reads R)
    (hgas : R.gas ≤ tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1) :
    RootRuns block tx t code (fun a => a.sender = snd ∧ t ≠ a.sender) (frameAcc t reads R.writes)
      (.finished (tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1 - R.gas) R.refund R.logs)
      (fun _ _ => []) := by
  refine ⟨.inl (fun _ => rfl), ?_⟩
  intro st bout index a g _ hadm ⟨hsnd, hts⟩ hcode hs
  replace hs : Acc.steps (view (entryState block st a tx t).world.state) _ = some g := hs
  rw [arunning_nil] at hcode
  subst hsnd
  have hig := (admitted_facts hsg hadm).2.2.2.2.1
  have hig' : (Transaction.intrinsicGas block.rules tx 0).1 = a.intrinsicGas := by rw [hig]
  have hcodeNe : (st.get t).code.size ≠ 0 := by
    have : (st.get t).code = code := hcode
    rw [this]; exact hne
  have hstore : ∀ k, storeOf (context block st a tx t) (entryState block st a tx t) k =
      (st.get t).storage.get k := by
    intro k
    show ((entryState block st a tx t).world.state.get t).storage.get k = _
    rw [entry_target_storage hsg hadm hts hcodeNe]
  obtain ⟨hrd, hws⟩ := steps_rds t reads _ g _ hs
  rw [steps_wrs] at hws
  have hg := (Option.some.inj hws).symm
  have hreads : ∀ r ∈ reads,
      storeOf (context block st a tx t) (entryState block st a tx t) r.1 = r.2 := by
    intro r hr
    have h := hrd r hr
    simp only [view, Val.word.injEq] at h
    rw [← toU256_toNat (storeOf _ _ r.1), show storeOf (context block st a tx t)
      (entryState block st a tx t) r.1 = ((entryState block st a tx t).world.state.get t).storage.get r.1
      from rfl, h, toU256_toNat]
  obtain ⟨out, e, hrun, hwo, hst, hgl, hrf, hlg⟩ :=
    hF (context block st a tx t) (entryState block st a tx t) rfl hcode rfl rfl rfl rfl hpr hnet hsen rfl rfl
      (fun k => by
        show (entryState block st a tx t).originalStorageValue (context block st a tx t).tx.originalState t k = _
        rw [entry_originalStorage, hstore])
      (fun k => warm_false hwk k) hreads (by show R.gas ≤ tx.gasLimit - a.intrinsicGas; rw [← hig']; exact hgas)
  have htE : ¬ (e.world.state.get t).isEmpty := by
    intro h
    apply hcodeNe
    rw [← (entry_target_fields (t := t) hsg hadm hts).2.2, ← hwo.code]
    exact h.1
  have htouch : (e.recordTouch block.rules true t).substate.touchedAccounts.toList = [] := by
    have hdec : decide (accountExistsAndIsEmpty e.world.state t) = false :=
      decide_eq_false (fun h => htE h.2)
    simp only [Frame.State.recordTouch, Frame.State.withSubstate, hdec, Bool.and_false,
      Bool.false_eq_true, if_false, hwo.touched]
    exact emptyAddressSet_toList
  rw [← arunning_nil] at hrun
  refine ⟨out, e, hrun, ?_, ?_, ?_, hlg, ?_, ?_⟩
  · rw [hg]
    funext key
    cases key with
    | acct b =>
      simp only [upd, look_acct_slots, Option.getD_none]
      by_cases hb : b = t
      · rw [hb]
        simp only [view, acctW, hwo.balance, hwo.nonce, hwo.code]
      · simp only [view, hwo.others b hb]
    | slot b y =>
      by_cases hb : b = t
      · rw [hb]
        have h1 := applyPairs_look t R.writes (storeOf (context block st a tx t) (entryState block st a tx t)) y
        have h2 : view (entryState block st a tx t).world.state (.slot t y) =
            .word (storeOf (context block st a tx t) (entryState block st a tx t) y).toNat := rfl
        have h3 : view e.world.state (.slot t y) =
            .word (storeOf (context block st a tx t) e y).toNat := rfl
        simp only [upd]
        rw [h2, h1, h3, hst]
      · simp only [upd, look_slot_other t R.writes b y hb, Option.getD_none, view, hwo.others b hb]
  · rw [hgl, hig']; rfl
  · rw [hrf]; show (0 : Int) + _ = _; exact Int.zero_add _
  · rw [hwo.selfDestructs]; exact emptyAddressSet_toList
  · intro _ x hx; rw [htouch] at hx; cases hx

/-- **A contract call whose frame a frame circuit gives inhabits `TxStmt`**: `rootStmt` of the
frame's `RootRuns` (`frameRuns_rootRuns`), with reads and writes the net reads and surviving writes
of the transaction's accesses. Who discharges the hypotheses: as in `frameRuns_rootRuns` and
`TxTreeStmt.rootStmt` (`hdep` on the frame's logs); `hts` a comparison of addresses. -/
def callStmt {block : BlockContext} {tx : Jaune.Transaction} (snd t : Address)
    (code : ByteArray) (m : OutW) (p : Nat) (S T Sf Cf : AcctW) (reads : List (U256 × U256)) (R : FrameOut)
    (rs ws : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t) (hpr : Priced block.rules)
    (hnet : block.rules.sstore.netMetering = true) (hsen : block.rules.sstore.stipendSentry = true)
    (hwk : ∀ k, (t, k) ∉ warmKeys tx)
    (hne : code.size ≠ 0) (hdel : ¬ isValidDelegation code) (hTc : T.code = kec code.data.toList)
    (hts : t ≠ snd)
    (hF : FrameRuns t code tx.data snd tx.value.toU256 reads R)
    (hgas : R.gas ≤ tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p)
    (hacc : Acc.net (txAcc block tx snd t p S T Sf Cf (frameAcc t reads R.writes)
      (.finished (tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1 - R.gas) R.refund R.logs)) =
        some (rs, ws))
    (hSf : credit Sf ((RootEnd.finished (tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1 - R.gas)
      R.refund R.logs).left block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf ((RootEnd.finished (tx.gasLimit - (Transaction.intrinsicGas block.rules tx 0).1 - R.gas)
      R.refund R.logs).used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2 *
        (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf R.logs m.deps = .ok D') :
    TxStmt X block tx m.txs :=
  rootStmt snd t code m p S T Sf Cf _ _ (fun a => a.sender = snd ∧ t ≠ a.sender) _ rs ws D' hsg hto hauth hpre
    (.inl hne) hdel hTc
    (fun st bout hc hG hS => by
      obtain ⟨a, h1, h2, h3⟩ := hadmit st bout hc hG hS
      exact ⟨a, h1, h2, h3, h2, by rw [h2]; exact hts⟩)
    (frameRuns_rootRuns hsg hpr hnet hsen hwk hne hF hgas) hacc hSf hCf hdep

#assert_std_axioms steps_rds steps_wrs frameRuns_rootRuns callStmt

end Dreggference.Evm.TxCallStmt
