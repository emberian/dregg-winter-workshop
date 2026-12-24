-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeKeeps

/-!
# Every function of the runtime keeps the memory's layout

`handler_one`: when a call of any function that the specification has comes back, the memory has one input region still, the rest is as long as it was, and what the calls see beside the machine is the same but for the
transaction and the allocator's mark. The invocations are among them, whatever the program that is invoked does.
-/

namespace SolanaLift.Ran
open Svm Svm.Sys SolanaLift.Layout SolanaLift.Layout.Alike
open Cpi (exec Shape)

set_option autoImplicit false

namespace Safe
variable {L : Memory} {e₀ : InvokeCtx} {α β γ : Type} {R : α → Prop} {Q : β → Prop}

open Lean Elab Tactic Meta in
/-- A first step that asks for a place to write, with what is known of the place. -/
elab "place" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless tgt.isAppOfArity ``Safe 5 do throwError "place: no goal of Safe"
  let x := (tgt.getArg! 3).consumeMData
  unless x.isAppOfArity ``Bind.bind 6 do throwError "place: no first step"
  match (x.getArg! 4).consumeMData.getAppFn with
  | .const ``Sys.st _ => evalTactic (← `(tactic| refine Safe.bind (Safe.st _ _ _) fun _ _ => ?_))
  | .const ``Sys.sliceSt _ => evalTactic (← `(tactic| refine Safe.bind (Safe.sliceSt _ _ _) fun _ _ => ?_))
  | _ => throwError "place: another step"

/-- Straight through what only looks. -/
macro "looks" : tactic => `(tactic| repeat' first
  | with_reducible exact Safe.pure trivial | with_reducible exact Safe.fail_bind _ _ | with_reducible exact Safe.throw_bind _ _ | with_reducible exact Safe.fail _ | with_reducible exact Safe.throw _
  | with_reducible exact Safe.setR0 _ | with_reducible exact Safe.charge _ | with_reducible exact Safe.chargeMemOp _ | with_reducible exact Safe.checkAlign | with_reducible exact Safe.getMem | with_reducible exact Safe.ld _ _ _ | with_reducible exact Safe.sliceLd _ _ _
  | with_reducible exact Safe.any (Safe.readBytes _ _) | with_reducible exact Safe.readSlice _ _ | with_reducible exact Safe.readSliceDescs _ _ _ | with_reducible exact Safe.readDescBytes _ | with_reducible exact Safe.pubkeyOf _ | with_reducible exact Safe.readPubkey _
  | with_reducible exact Safe.loadU64 _ | with_reducible exact Safe.storeU64 _ _ | with_reducible exact Safe.readSerialized _ _ | with_reducible exact Safe.any Safe.getCtx | with_reducible exact Safe.liftTxn _ | with_reducible exact Safe.any (Safe.st _ _ _) | with_reducible exact Safe.any (Safe.sliceSt _ _ _)
  | place
  | with_reducible refine Safe.bind (R := fun _ => True) ?_ fun _ _ => ?_
  | with_reducible refine Safe.ite (fun _ => ?_) fun _ => ?_
  | with_reducible refine Safe.forIn_array _ _ _ trivial fun _ _ _ _ => ?_
  | with_reducible refine Safe.forIn_range _ _ _ trivial fun _ _ _ => ?_
  | split
  | dsimp only)

theorem translateString (va n : Nat) : Safe L e₀ (Sys.translateString va n) fun _ => True := by unfold Sys.translateString; looks

theorem abort (a b c d e : Nat) : Safe L e₀ (Sys.abort a b c d e) fun _ => True := fail _
theorem panic (a b c d e : Nat) : Safe L e₀ (Sys.panic a b c d e) fun _ => True := by
  unfold Sys.panic; exact bind (charge _) fun _ _ => bind (translateString _ _) fun _ _ => fail _
theorem log (a b c d e : Nat) : Safe L e₀ (Sys.log a b c d e) fun _ => True := by
  unfold Sys.log; exact bind (charge _) fun _ _ => bind (translateString _ _) fun _ _ => setR0 _
theorem log64 (a b c d e : Nat) : Safe L e₀ (Sys.log64 a b c d e) fun _ => True := by unfold Sys.log64; looks
theorem logComputeUnits (a b c d e : Nat) : Safe L e₀ (Sys.logComputeUnits a b c d e) fun _ => True := by unfold Sys.logComputeUnits; looks
theorem logPubkey (a b c d e : Nat) : Safe L e₀ (Sys.logPubkey a b c d e) fun _ => True := by unfold Sys.logPubkey; looks
theorem logData (a b c d e : Nat) : Safe L e₀ (Sys.logData a b c d e) fun _ => True := by unfold Sys.logData; looks

theorem allocFree (a b c d e : Nat) : Safe L e₀ (Sys.allocFree a b c d e) fun _ => True := by
  unfold Sys.allocFree
  refine bind checkAlign fun _ _ => ite (fun _ => setR0 _) fun _ => get_ fun s _ => ?_
  exact ite (fun _ => setR0 _) fun _ => bind (modifyCtx fun c ⟨h, t, e⟩ => by subst e; exact ⟨_, t, rfl⟩) fun _ _ => setR0 _

theorem memmoveCore (d s n : Nat) : Safe L e₀ (Sys.memmoveCore d s n) fun _ => True := by
  unfold Sys.memmoveCore
  exact ite (fun _ => pure trivial) fun _ => one _ _ _ _ fun o h => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun b k => writeSlice h _ k
theorem memmove (a b c d e : Nat) : Safe L e₀ (Sys.memmove a b c d e) fun _ => True := by
  unfold Sys.memmove; exact bind (chargeMemOp _) fun _ _ => bind (setR0 _) fun _ _ => memmoveCore _ _ _
theorem memcpy (a b c d e : Nat) : Safe L e₀ (Sys.memcpy a b c d e) fun _ => True := by
  unfold Sys.memcpy; exact bind (chargeMemOp _) fun _ _ => bind (setR0 _) fun _ _ => ite (fun _ => fail_bind _ _) fun _ => memmoveCore _ _ _
theorem memset (a b c d e : Nat) : Safe L e₀ (Sys.memset a b c d e) fun _ => True := by
  unfold Sys.memset
  exact bind (setR0 _) fun _ _ => bind (chargeMemOp _) fun _ _ => ite (fun _ => pure trivial) fun _ => one _ _ _ _ fun o h => writeSlice h _ (by simp [Bytes.size_mk])
theorem memcmp (a b c d e : Nat) : Safe L e₀ (Sys.memcmp a b c d e) fun _ => True := by
  unfold Sys.memcmp
  refine bind (setR0 _) fun _ _ => bind (chargeMemOp _) fun _ _ => bind (sliceLd _ _ _) fun _ _ => bind (sliceLd _ _ _) fun _ _ => one _ _ _ _ fun o h => ?_
  cases o with
  | none => exact fail _
  | some l => exact bind (readSlice _ _) fun _ _ => bind (readSlice _ _) fun _ _ => writeBytes (h.2 l rfl) _ (Nat.le_of_eq (le_size _ _))

theorem hash {h : ByteArray → ByteArray} {out : Nat} (hs : ∀ m, (h m).size = out) (a b c d e : Nat) : Safe L e₀ (Sys.hashSyscall h out a b c d e) fun _ => True := by
  unfold Sys.hashSyscall
  refine ite (fun _ => fail_bind _ _) fun _ => bind (charge _) fun _ _ => one _ _ _ _ fun o k => bind (readSliceDescs _ _ _) fun _ _ => bind (R := fun _ => True) ?_ fun _ _ => bind (writeSlice k _ (Nat.le_of_eq (hs _))) fun _ _ => setR0 _
  looks

theorem secp256k1Recover (a b c d e : Nat) : Safe L e₀ (Sys.secp256k1Recover a b c d e) fun _ => True := by
  unfold Sys.secp256k1Recover
  refine bind (charge _) fun _ _ => one _ _ _ _ fun o k => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun _ _ => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun _ _ => ite (fun _ => setR0 _) fun _ => ?_
  split
  · rename_i x hx
    exact bind (writeSlice k _ (Nat.le_of_eq (recovered_size hx))) fun _ _ => setR0 _
  · exact setR0 _

theorem curveGroup (id : Nat) : Safe L e₀ (Sys.curveGroup id) Sized := fun s g s' i e => by
  have sz := group_sized e
  have : Safe L e₀ (Sys.curveGroup id) fun _ => True := by unfold Sys.curveGroup; looks
  exact ⟨(this s g s' i e).1, sz⟩

theorem writeCurveResult (va n : Nat) (r : Option ByteArray) (p : Bool) (h : ∀ b, r = some b → b.size = n) : Safe L e₀ (Sys.writeCurveResult va n r p) fun _ => True := by
  unfold Sys.writeCurveResult
  cases r with
  | none => exact setR0 _
  | some b =>
    have last : ∀ o, Fit L n o → Safe L e₀ (Sys.writeSlice o b >>= fun _ => Sys.setR0 0) fun _ => True := fun o k => bind (writeSlice k _ (Nat.le_of_eq (h b rfl))) fun _ _ => setR0 _
    dsimp only
    refine ite (fun _ => ?_) fun _ => one _ _ _ _ fun o k => ?_
    · rw [map_eq_pure_bind]; exact bind (bind (Q := Fit L n) (st _ _ _) fun l h => pure ⟨h.1, fun _ e => by cases e; exact h.2⟩) last
    · exact bind (pure k) last

theorem readCurveBytes (a n : Nat) : Safe L e₀ (Sys.readCurveBytes a n) fun _ => True := by unfold Sys.readCurveBytes; looks

theorem curveValidatePoint (a b c d e : Nat) : Safe L e₀ (Sys.curveValidatePoint a b c d e) fun _ => True := by
  unfold Sys.curveValidatePoint
  exact bind (curveGroup _) fun _ _ => bind (charge _) fun _ _ => bind (readCurveBytes _ _) fun _ _ => setR0 _
theorem curveGroupOp (a b c d e : Nat) : Safe L e₀ (Sys.curveGroupOp a b c d e) fun _ => True := by
  unfold Sys.curveGroupOp
  refine bind (curveGroup _) fun g sz => ?_
  split
  · exact bind (charge _) fun _ _ => bind (readCurveBytes _ _) fun _ _ => bind (readCurveBytes _ _) fun _ _ => writeCurveResult _ _ _ _ fun b h => sz.op _ _ _ b h
  · exact fail _
theorem curveMultiscalarMul (a b c d e : Nat) : Safe L e₀ (Sys.curveMultiscalarMul a b c d e) fun _ => True := by
  unfold Sys.curveMultiscalarMul
  refine ite (fun _ => fail_bind _ _) fun _ => bind (curveGroup _) fun g sz => ?_
  split
  · rename_i m hm
    refine bind (charge _) fun _ _ => ite (fun _ => writeCurveResult _ _ _ _ fun b h => by cases h; exact (sz.msm m hm).1) fun _ => ?_
    exact bind (readCurveBytes _ _) fun _ _ => bind (readCurveBytes _ _) fun _ _ => writeCurveResult _ _ _ _ fun b h => (sz.msm m hm).2 _ _ _ b h
  · exact fail _
theorem curveDecompress (a b c d e : Nat) : Safe L e₀ (Sys.curveDecompress a b c d e) fun _ => True := by
  unfold Sys.curveDecompress
  refine bind (curveGroup _) fun g sz => ?_
  split
  · rename_i m hm
    exact bind (charge _) fun _ _ => bind (readCurveBytes _ _) fun _ _ => writeCurveResult _ _ _ _ fun b h => sz.dec m hm _ b h
  · exact fail _
theorem curvePairingMap (a b c d e : Nat) : Safe L e₀ (Sys.curvePairingMap a b c d e) fun _ => True := by
  unfold Sys.curvePairingMap
  split
  · exact bind (charge _) fun _ _ => bind (sliceLd _ _ _) fun _ _ => bind (readSlice _ _) fun _ _ => bind (sliceLd _ _ _) fun _ _ => bind (readSlice _ _) fun _ _ => writeCurveResult _ _ _ _ fun b h => pairs_size h
  · exact fail _

theorem sysvarOut (out al n cost : Nat) (sl : Bool) : Safe L e₀ (Sys.sysvarOut out al n cost sl) (Fit L n) := by
  unfold Sys.sysvarOut
  exact bind (charge _) fun _ _ => bind getCtx fun _ _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => one _ _ _ _ fun o h => pure h

theorem getClock (a b c d e : Nat) : Safe L e₀ (Sys.getClock a b c d e) fun _ => True := by
  unfold Sys.getClock
  refine bind (sysvarOut _ _ _ _ _) fun o h => bind getCtx fun _ _ => ?_
  split
  · exact bind (writeSlice h _ (by simp only [ClockSysvar.encode_eq, ByteArray.size_append, le_size]; decide)) fun _ _ => setR0 _
  · exact fail _
theorem getEpochSchedule (a b c d e : Nat) : Safe L e₀ (Sys.getEpochSchedule a b c d e) fun _ => True := by
  unfold Sys.getEpochSchedule
  refine bind (sysvarOut _ _ _ _ _) fun o h => bind getCtx fun _ _ => ?_
  split
  · exact bind (writeSlice h _ (by simp only [EpochSchedule.encodeVm_eq, ByteArray.size_append, le_size]; decide)) fun _ _ => setR0 _
  · exact fail _
theorem getRent (a b c d e : Nat) : Safe L e₀ (Sys.getRent a b c d e) fun _ => True := by
  unfold Sys.getRent
  refine bind (sysvarOut _ _ _ _ _) fun o h => bind getCtx fun _ _ => ?_
  split
  · exact bind (writeSlice h _ (by simp only [RentSysvar.encode_eq, ByteArray.size_append, ByteArray.size_push, le_size, Path.zeros_size]; decide)) fun _ _ => setR0 _
  · exact fail _
theorem getLastRestartSlot (a b c d e : Nat) : Safe L e₀ (Sys.getLastRestartSlot a b c d e) fun _ => True := by
  unfold Sys.getLastRestartSlot
  refine bind (sysvarOut _ _ _ _ _) fun o h => bind getCtx fun _ _ => ?_
  split
  · exact bind (writeSlice h _ (by simp only [LastRestartSlot.encode_eq, ByteArray.size_append, ByteArray.size_push, le_size, Path.zeros_size]; decide)) fun _ _ => setR0 _
  · exact fail _
theorem getEpochRewards (sound : ∀ r, e₀.sysvars.epochRewards = some r → r.parentBlockhash.size = 32) (a b c d e : Nat) : Safe L e₀ (Sys.getEpochRewards a b c d e) fun _ => True := by
  unfold Sys.getEpochRewards
  refine bind (charge _) fun _ _ => bind getCtx fun x hx => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun l h => ?_
  obtain ⟨_, _, rfl⟩ := hx
  split
  · rename_i r hr
    exact bind (writeBytes h.2 _ (Nat.le_of_eq (rewards_size (sound r hr)))) fun _ _ => setR0 _
  · exact fail _
theorem getEpochStake (a b c d e : Nat) : Safe L e₀ (Sys.getEpochStake a b c d e) fun _ => True := by unfold Sys.getEpochStake; looks
theorem getSysvar (a b c d e : Nat) : Safe L e₀ (Sys.getSysvar a b c d e) fun _ => True := by
  unfold Sys.getSysvar
  refine bind (sysvarOut _ _ _ _ _) fun o h => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun _ _ => ite (fun _ => fail_bind _ _) fun _ => bind getCtx fun _ _ => ?_
  dsimp only
  split
  · exact setR0 _
  · exact ite (fun _ => setR0 _) fun _ => bind (writeSlice h _ (by simp only [ByteArray.size_extract]; omega)) fun _ _ => setR0 _
theorem getStackHeight (a b c d e : Nat) : Safe L e₀ (Sys.getStackHeight a b c d e) fun _ => True := by unfold Sys.getStackHeight; looks

theorem getReturnData (a b c d e : Nat) : Safe L e₀ (Sys.getReturnData a b c d e) fun _ => True := by
  unfold Sys.getReturnData
  refine bind (charge _) fun _ _ => bind getCtx fun x _ => ite (fun _ => ?_) fun _ => setR0 _
  refine bind (charge _) fun _ _ => bind (translateMut _) fun os k => ?_
  match os, k with
  | [o, none], k => exact fail _
  | [o, some p], k =>
    exact bind (writeSlice k.1 _ (by simp only [ByteArray.size_extract]; omega)) fun _ _ => bind (writeBytes (k.2.1.2 p rfl) _ (Nat.le_of_eq (Pubkey.size_eq _))) fun _ _ => setR0 _
theorem setReturnData (a b c d e : Nat) : Safe L e₀ (Sys.setReturnData a b c d e) fun _ => True := by
  unfold Sys.setReturnData
  refine bind (charge _) fun _ _ => ite (fun _ => fail_bind _ _) fun _ => bind (sliceLd _ _ _) fun _ _ => bind (readSlice _ _) fun _ _ => bind getCtx fun x _ => ?_
  split
  · exact bind (modifyCtx fun c ⟨h, t, e⟩ => by subst e; exact ⟨h, _, rfl⟩) fun _ _ => setR0 _
  · exact fail _

theorem fit_cons {q : Query} {qs : List Query} {os : List (Option Loc)} (h : Fit_ L (q :: qs) os) : ∃ o os', os = o :: os' ∧ Fit L q.sz o ∧ Fit_ L qs os' := by
  cases os with
  | nil => exact h.elim
  | cons o os => exact ⟨o, os, rfl, h.1, h.2⟩

/-- A loop that writes 34 bytes for each. -/
theorem lengths {γ : Type} (f : γ → ByteArray → SysM (ForInStep ByteArray)) (xs : List γ) : ∀ init : ByteArray, (∀ x b, Safe L e₀ (f x b) fun r => ∃ b', r = .yield b' ∧ b'.size = b.size + 34) →
    Safe L e₀ (forIn xs init f) fun b => b.size = init.size + xs.length * 34 := by
  induction xs with
  | nil => intro init _; exact pure (by simp)
  | cons x xs ih =>
    intro init h
    rw [List.forIn_cons]
    refine bind (h x init) fun r k => ?_
    obtain ⟨b, rfl, hb⟩ := k
    exact (ih b h).mono fun c hc => by rw [hc, hb, List.length_cons]; omega

theorem two_words (l l' : Loc) (v v' : U64) {k : Unit → SysM Unit} (h : ∀ u, Safe L e₀ (k u) fun _ => True) : Safe L e₀ (Sys.getMem >>= fun m => Sys.setMem ((m.store l 8 v).store l' 8 v') >>= k) fun _ => True := fun s u s' i e => by
  obtain ⟨m, s1, e1, e⟩ := Cpi.Kept.ok_bind e
  cases e1
  obtain ⟨x, s1, e1, e⟩ := Cpi.Kept.ok_bind e
  cases e1
  refine h _ _ _ _ ?_ e
  exact i.mem ((Cpi.shape_store _ _ _ _).trans (Cpi.shape_store _ _ _ _)) _ rfl rfl rfl

theorem getProcessedSiblingInstruction (a b c d e : Nat) : Safe L e₀ (Sys.getProcessedSiblingInstruction a b c d e) fun _ => True := by
  unfold Sys.getProcessedSiblingInstruction
  refine bind (charge _) fun _ _ => bind getCtx fun x _ => ?_
  dsimp only
  split
  · exact setR0 _
  · rename_i i _
    refine one _ _ _ _ fun o k => ?_
    cases o with
    | none => exact fail _
    | some h =>
      refine bind (readBytes _ _) fun raw _ => ite (fun eq => ?_) fun _ => ?_
      · refine bind (translateMut _) fun os k => ?_
        obtain ⟨p, os, rfl, k1, k⟩ := fit_cons k
        obtain ⟨d, os, rfl, k2, k⟩ := fit_cons k
        obtain ⟨a, os, rfl, k3, k⟩ := fit_cons k
        obtain ⟨z, os, rfl, -, k⟩ := fit_cons k
        cases os with
        | cons _ _ => exact k.elim
        | nil =>
        cases p with
        | none => exact fail _
        | some p =>
          dsimp only
          split
          · refine bind (writeBytes (k1.2 p rfl) _ (Nat.le_of_eq (Pubkey.size_eq _))) fun _ _ => bind (writeSlice k2 _ (Nat.le_of_eq eq.1.symm)) fun _ _ => ?_
            refine bind (R := fun ms : ByteArray => ms.size = i.accounts.size * 34) ?_ fun ms hs => bind (writeSlice k3 _ ?_) fun _ _ => setR0 _
            · rw [← Array.forIn_toList]
              refine (lengths _ _ _ fun x b => ?_).mono fun ms h => by simpa using h
              split
              · exact pure ⟨_, rfl, by simp only [ByteArray.size_append, Pubkey.size_eq, Bytes.size_mk]; simp⟩
              · exact fail _
            · have big := k3.1
              dsimp only at big ⊢
              rw [Alike.unsat big, eq.2, hs]; exact Nat.le_refl _
          · exact fail _
      · exact two_words _ _ _ _ fun _ => setR0 _

theorem translatePdaInputs (a b c : Nat) : Safe L e₀ (Sys.translatePdaInputs a b c) fun _ => True := by unfold Sys.translatePdaInputs; looks
theorem createProgramAddress (a b c d e : Nat) : Safe L e₀ (Sys.createProgramAddress a b c d e) fun _ => True := by
  unfold Sys.createProgramAddress
  refine bind (charge _) fun _ _ => bind (translatePdaInputs _ _ _) fun x _ => ?_
  obtain ⟨seeds, pid⟩ := x
  dsimp only
  split
  · exact setR0 _
  · rename_i x h
    exact one _ _ _ _ fun o k => bind (writeSlice k _ (Nat.le_of_eq (pda_size h))) fun _ _ => setR0 _
theorem tryFindProgramAddress (a b c d e : Nat) : Safe L e₀ (Sys.tryFindProgramAddress a b c d e) fun _ => True := by
  unfold Sys.tryFindProgramAddress
  refine bind (charge _) fun _ _ => bind (translatePdaInputs _ _ _) fun x _ => ?_
  obtain ⟨seeds, pid⟩ := x
  dsimp only
  refine bind (R := fun _ => True) (forIn_range _ _ _ trivial fun i r _ => ?_) fun r _ => ?_
  · split
    · rename_i x h
      refine bind (translateMut _) fun os k => ?_
      match os, k with
      | [none, _], _ => exact fail_bind _ _
      | [some b, a], k => exact bind (writeSlice k.2.1 _ (Nat.le_of_eq (pda_size h))) fun _ _ => bind (writeBytes (k.1.2 b rfl) _ (by simp [Bytes.size_mk])) fun _ _ => bind (setR0 _) fun _ _ => pure trivial
    · exact bind (charge _) fun _ _ => pure trivial
  · split
    · exact pure trivial
    · exact setR0 _

theorem poseidon (a b c d e : Nat) : Safe L e₀ (Sys.poseidon a b c d e) fun _ => True := by
  unfold Sys.poseidon
  refine ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (charge _) fun _ _ => one _ _ _ _ fun o k => ?_
  refine ite (fun _ => setR0 _) fun _ => bind (readSliceDescs _ _ _) fun _ _ => bind (R := fun _ => True) (by looks) fun _ _ => ?_
  dsimp only
  split
  · exact bind (writeSlice k _ (Nat.le_of_eq (num_size _ _ _))) fun _ _ => setR0 _
  · exact setR0 _

theorem bigModExp (a b c d e : Nat) : Safe L e₀ (Sys.bigModExp a b c d e) fun _ => True := by
  unfold Sys.bigModExp
  refine bind (charge _) fun _ _ => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun _ _ => ?_
  dsimp only
  refine ite (fun _ => fail_bind _ _) fun _ => bind (readDescBytes _) fun _ _ => bind (charge _) fun _ _ => bind (readDescBytes _) fun _ _ => bind (readDescBytes _) fun _ _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun l h => ?_
  exact bind (writeBytes h.2 _ (Nat.le_of_eq (le_size _ _))) fun _ _ => setR0 _

theorem bnSyscall {cost n : Nat} {f : ByteArray → Option ByteArray} (hf : ∀ x b, f x = some b → b.size = n) (a b c : Nat) : Safe L e₀ (Sys.bnSyscall cost n f a b c) fun _ => True := by
  unfold Sys.bnSyscall
  refine bind (charge _) fun _ _ => one _ _ _ _ fun o k => bind (sliceLd _ _ _) fun _ _ => bind (readSlice _ _) fun x _ => ?_
  split
  · exact bind (writeSlice k _ (Nat.le_of_eq (hf _ _ ‹_›))) fun _ _ => setR0 _
  · exact setR0 _

theorem altBn128GroupOp (a b c d e : Nat) : Safe L e₀ (Sys.altBn128GroupOp a b c d e) fun _ => True := by
  unfold Sys.altBn128GroupOp
  refine ite (fun _ => fail_bind _ _) fun _ => ?_
  dsimp only
  split
  · exact bnSyscall (fun _ _ => bn_g1Add) _ _ _
  · exact bnSyscall (fun _ _ => bn_g1Mul) _ _ _
  · exact bnSyscall (fun _ _ => bn_g2Add) _ _ _
  · exact bnSyscall (fun _ _ => bn_g2Mul) _ _ _
  · exact bnSyscall (fun _ _ => bn_pairing) _ _ _
  · exact fail _
theorem altBn128Compression (a b c d e : Nat) : Safe L e₀ (Sys.altBn128Compression a b c d e) fun _ => True := by
  unfold Sys.altBn128Compression
  refine ite (fun _ => fail_bind _ _) fun _ => ?_
  dsimp only
  split
  · exact bnSyscall (fun _ _ => bn_g1Compress) _ _ _
  · exact bnSyscall (fun _ _ => bn_g1Decompress) _ _ _
  · exact bnSyscall (fun _ _ => bn_g2Compress) _ _ _
  · exact bnSyscall (fun _ _ => bn_g2Decompress) _ _ _
  · exact fail _

/-! ### The invocations -/

theorem translateInstruction (abi : CpiAbi) (va : Nat) : Safe L e₀ (Sys.translateInstruction abi va) fun _ => True := by unfold Sys.translateInstruction; looks
theorem translateSigners (va n : Nat) (p : Pubkey) : Safe L e₀ (Sys.translateSigners va n p) fun _ => True := by unfold Sys.translateSigners; looks

/-- The caller's copy of an account has room for the owner and for as much data as is said of it. -/
structure Own (L : Memory) (ca : CallerAccount) : Prop where
  owner : Fits L ca.owner 32
  data : Fit L ca.serializedLen ca.data

theorem translateCallerAccount (older : e₀.features.active .virtual_address_space_adjustments = false) (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (j c : Nat) (w : Bool) : Safe L e₀ (Sys.translateCallerAccount abi iv raw j c w) (Own L) := by
  unfold Sys.translateCallerAccount
  refine bind getCtx fun x hx => ?_
  have old : x.features.active .virtual_address_space_adjustments = false := by obtain ⟨_, _, rfl⟩ := hx; exact older
  clear hx older
  cases abi with
  | c =>
    refine ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (R := fun _ => True) (pure trivial) fun la _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun lam _ => bind (st _ _ _) fun ow h => ?_
    refine bind (R := fun _ => True) (pure trivial) fun p _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun ln _ => bind (loadU64 _) fun n _ => ite (fun _ => fail_bind _ _) fun _ => ?_
    refine ite (fun h => by simp [old] at h) fun _ => ite (fun h => by simp [old] at h) fun _ => bind (sliceSt _ _ _) fun o k => bind (R := fun q => Fit L q.2 q.1) (pure k) fun q k => bind (charge _) fun _ _ => pure ⟨h.2, k⟩
  | rust =>
    refine ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (ld _ _ _) fun _ _ => bind (loadU64 _) fun v _ => ite (fun _ => fail_bind _ _) fun _ => bind (R := fun _ => True) (pure trivial) fun la _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun lam _ => bind (st _ _ _) fun ow h => ?_
    refine ite (fun _ => fail_bind _ _) fun _ => bind (ld _ _ _) fun _ _ => bind (readBytes _ _) fun _ _ => bind (R := fun _ => True) (pure trivial) fun p _ => ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (st _ _ _) fun ln _ => bind (loadU64 _) fun n _ => ite (fun _ => fail_bind _ _) fun _ => ?_
    refine ite (fun h => by simp [old] at h) fun _ => ite (fun h => by simp [old] at h) fun _ => bind (sliceSt _ _ _) fun o k => bind (R := fun q => Fit L q.2 q.1) (pure k) fun q k => bind (charge _) fun _ _ => pure ⟨h.2, k⟩

theorem translateAccounts (older : e₀.features.active .virtual_address_space_adjustments = false) (abi : CpiAbi) (iv : Nat) (raw : ByteArray) (ks : Array ByteArray) (i : InstrInfo) : Safe L e₀ (Sys.translateAccounts abi iv raw ks i) fun cas => ∀ ca ∈ cas, Own L ca := by
  unfold Sys.translateAccounts
  refine bind (R := fun cas => ∀ ca ∈ cas, Own L ca) (forIn'_range _ _ _ (fun _ h => by simp at h) fun x m b hb => ?_) fun _ h => pure h
  dsimp only
  refine ite (fun _ => pure hb) fun _ => bind getCtx fun c _ => ?_
  split
  · refine ite (fun _ => bind (charge _) fun _ _ => pure hb) fun _ => ?_
    split
    · exact bind (translateCallerAccount older _ _ _ _ _ _) fun ca h => pure fun x m => by
        rcases Array.mem_push.1 m with m | rfl
        · exact hb x m
        · exact h
    · exact fail _
  · exact fail _

theorem updateCalleeAccount (older : e₀.features.active .virtual_address_space_adjustments = false) (ca : CallerAccount) : Safe L e₀ (Sys.updateCalleeAccount ca) fun _ => True := by
  unfold Sys.updateCalleeAccount
  refine bind getCtx fun x hx => ?_
  have old : x.features.active .virtual_address_space_adjustments = false := by obtain ⟨_, _, rfl⟩ := hx; exact older
  clear hx older
  dsimp only
  split
  case h_2 => exact fail _
  have own : ∀ (a : Account) (b : Bool), Safe L e₀ (Sys.readPubkey ca.owner >>= fun owner => if a.owner ≠ owner then (Sys.liftTxn (·.setOwner x.instr ca.indexInCaller owner) >>= fun _ => Pure.pure true) else Pure.pure b) fun _ => True := fun _ _ =>
    bind (readPubkey _) fun _ _ => ite (fun _ => bind (liftTxn _) fun _ _ => pure trivial) fun _ => pure trivial
  have rest : ∀ a : Account, Safe L e₀ (Sys.readSerialized ca.data ca.serializedLen >>= fun bytes => Sys.getCtx >>= fun c => (match c.txn.canDataBeResized x.instr ca.indexInCaller ca.serializedLen with
      | .ok () => Sys.liftTxn (·.setDataFromSlice x.instr ca.indexInCaller bytes) >>= fun _ => (Sys.readPubkey ca.owner >>= fun owner => if a.owner ≠ owner then (Sys.liftTxn (·.setOwner x.instr ca.indexInCaller owner) >>= fun _ => Pure.pure true) else Pure.pure false)
      | .error e => if a.data ≠ bytes then (Sys.fail (.instr e) >>= fun _ : Unit => (Sys.readPubkey ca.owner >>= fun owner => if a.owner ≠ owner then (Sys.liftTxn (·.setOwner x.instr ca.indexInCaller owner) >>= fun _ => Pure.pure true) else Pure.pure false))
          else (Sys.readPubkey ca.owner >>= fun owner => if a.owner ≠ owner then (Sys.liftTxn (·.setOwner x.instr ca.indexInCaller owner) >>= fun _ => Pure.pure true) else Pure.pure false) : SysM Bool)) fun _ => True := fun a =>
    bind (readSerialized _ _) fun bytes _ => bind getCtx fun c _ => by
      split
      · exact bind (liftTxn _) fun _ _ => own a false
      · exact ite (fun _ => fail_bind _ _) fun _ => own a false
  refine bind (loadU64 _) fun _ _ => ite (fun _ => bind (liftTxn _) fun _ _ => ?_) fun _ => ?_
  · exact ite (fun h => by simp [old] at h) fun _ => rest _
  · exact ite (fun h => by simp [old] at h) fun _ => rest _

theorem zeroSerialized (l : Option Loc) (a b : Nat) : Safe L e₀ (Sys.zeroSerialized l a b) fun _ => True := by
  unfold Sys.zeroSerialized
  cases l with
  | none => exact pure trivial
  | some l =>
    refine getMem_ fun m hm => ite (fun h => ?_) fun _ => pure trivial
    refine writeBytes (n := min (l.off + b) (m.bytes l.region).size - (l.off + a)) (.inr ?_) _ (Nat.le_of_eq (Path.zeros_size _))
    rw [← hm]
    show l.off + a + _ ≤ (m.bytes l.region).size
    omega

theorem writeSerialized {o : Option Loc} {n : Nat} (h : Fit L n o) (b : ByteArray) (k : b.size ≤ n) : Safe L e₀ (Sys.writeSerialized o b) fun _ => True := by
  unfold Sys.writeSerialized
  cases o with
  | none => exact pure trivial
  | some l => exact writeBytes (h.2 l rfl) b k

theorem updateCallerAccount (older : e₀.features.active .virtual_address_space_adjustments = false) {ca : CallerAccount} (own : Own L ca) : Safe L e₀ (Sys.updateCallerAccount ca) fun _ => True := by
  unfold Sys.updateCallerAccount
  refine bind getCtx fun x hx => ?_
  obtain ⟨_, t, rfl⟩ := hx
  dsimp only
  rw [older]
  split
  case h_2 => exact fail _
  rename_i a _
  refine bind (storeU64 _ _) fun _ _ => bind (writeBytes own.owner _ (Nat.le_of_eq (Pubkey.size_eq _))) fun _ _ => bind (loadU64 _) fun prev _ => ite (fun _ => fail_bind _ _) fun _ => ?_
  have last : ∀ (o : Option Loc) (n : Nat), Fit L n o → Safe L e₀ (if n ≠ a.data.size then (Sys.fail (.instr .accountDataTooSmall) >>= fun _ : Unit => Sys.writeSerialized o a.data : SysM Unit) else Sys.writeSerialized o a.data) fun _ => True := fun o n h =>
    ite (fun _ => fail_bind _ _) fun c => writeSerialized h _ (by omega)
  simp only [Bool.false_and, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  refine ite (fun _ => ?_) fun _ => last _ _ own.data
  have rest : Safe L e₀ (do
      let data ← Sys.sliceSt ca.vmDataAddr 1 a.data.size
      Sys.storeU64 ca.len a.data.size
      let l ← Sys.st (ca.vmDataAddr - 8) 8 8
      Sys.storeU64 l a.data.size
      if a.data.size ≠ a.data.size then
        Sys.fail (.instr .accountDataTooSmall) >>= fun _ : Unit => Sys.writeSerialized data a.data
      else Sys.writeSerialized data a.data) fun _ => True :=
    bind (sliceSt _ _ _) fun o h => bind (storeU64 _ _) fun _ _ => bind (st _ _ _) fun _ _ => bind (storeU64 _ _) fun _ _ => last _ _ h
  exact ite (fun _ => ite (fun _ => fail_bind _ _) fun _ => bind (zeroSerialized _ _ _) fun _ _ => rest) fun _ => rest

theorem invokeSignedCore (older : e₀.features.active .virtual_address_space_adjustments = false) (abi : CpiAbi) (o : Invoker) (a b c d e : Nat) : Safe L e₀ (Sys.invokeSignedCore abi o a b c d e) fun _ => True := by
  unfold Sys.invokeSignedCore
  refine bind (charge _) fun _ _ => bind (translateInstruction _ _) fun ci _ => bind getCtx fun x _ => ?_
  split
  case h_2 => exact fail _
  refine bind (translateSigners _ _ _) fun si _ => ite (fun _ => fail_bind _ _) fun _ => ?_
  cases prepareInstruction x.txn x.instr ci si with
  | error e => exact fail_bind _ _
  | ok callee =>
  refine bind (R := fun _ => True) (pure trivial) fun callee _ => ?_
  refine ite (fun _ => fail_bind _ _) fun _ => bind (sliceLd _ _ _) fun _ _ => ite (fun _ => fail_bind _ _) fun _ => bind (charge _) fun _ _ => bind (readSlice _ _) fun raw _ => bind (R := fun _ => True) ?_ fun ks _ => ?_
  · looks
  refine bind (translateAccounts older _ _ _ _ _) fun cas own => bind (R := fun _ => True) (forIn_array _ _ _ trivial fun ca _ _ _ => bind (updateCalleeAccount older ca) fun _ _ => pure trivial) fun fl _ => get_ fun s i => ?_
  refine bind (R := fun _ => True) (fun s1 u s' i1 e1 => ?_) fun _ _ => ?_
  · cases e1
    obtain ⟨h, t, e⟩ := i.ctx
    exact ⟨⟨i.flat, i.shape, h, _, by rw [e]⟩, trivial⟩
  have last : Safe L e₀ (do
      Sys.setR0 0
      for ca in cas do
        if ca.writable then Sys.updateCallerAccount ca
      if (← Sys.getCtx).features.active .virtual_address_space_adjustments then
        for (ca, r) in cas.zip fl do
          if r then Sys.updateCallerRegion ca) fun _ => True := by
    refine bind (setR0 _) fun _ _ => bind (R := fun _ => True) (forIn_array _ _ _ trivial fun ca m _ _ => ite (fun _ => bind (updateCallerAccount older (own ca m)) fun _ _ => pure trivial) fun _ => pure trivial) fun _ _ => bind getCtx fun x hx => ?_
    obtain ⟨_, _, rfl⟩ := hx
    dsimp only
    rw [older]
    exact pure trivial
  split
  · exact throw_bind _ _
  · exact last

theorem invokeSigned (older : e₀.features.active .virtual_address_space_adjustments = false) (flat : Cpi.flatRegions e₀.regions = true) (abi : CpiAbi) (o : Invoker) (a b c d e : Nat) : Safe L e₀ (Sys.invokeSigned abi o a b c d e) fun _ => True := fun s u s' i ran => by
  rw [Cpi.invokeSigned_run] at ran
  dsimp only at ran
  have start : Held L e₀ { s with ctx := { s.ctx with txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } } := by
    obtain ⟨h, t, e⟩ := i.ctx
    exact ⟨i.flat, i.shape, h, _, by rw [e]⟩
  rcases hx : exec (Sys.invokeSignedCore abi o a b c d e) { s with ctx := { s.ctx with txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } } with ⟨r, x⟩
  rw [hx] at ran
  cases r with
  | error h => cases h <;> cases ran
  | ok v =>
    obtain ⟨k, -⟩ := invokeSignedCore older abi o a b c d e _ v x start hx
    obtain rfl := (Prod.mk.inj ran).2
    refine ⟨⟨k.flat, ?_, k.ctx⟩, trivial⟩
    obtain ⟨h, t, e⟩ := k.ctx
    have fl : Cpi.flatRegions x.ctx.regions = true := by rw [e]; exact flat
    rw [Cpi.push_flat fl]
    exact ⟨k.shape.rodata, k.shape.stack, k.shape.heap, k.shape.input, rfl⟩

/-- **All of them.** -/
theorem every (older : e₀.features.active .virtual_address_space_adjustments = false) (flat : Cpi.flatRegions e₀.regions = true) (sound : ∀ r, e₀.sysvars.epochRewards = some r → r.parentBlockhash.size = 32) (o : Invoker) {name : String} {sc : Syscall}
    (h : (name, sc) ∈ Sys.table o) (a b c d e : Nat) : Safe L e₀ (sc a b c d e) fun _ => True := by
  simp only [Sys.table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
    ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact abort _ _ _ _ _
  · exact panic _ _ _ _ _
  · exact allocFree _ _ _ _ _
  · exact log _ _ _ _ _
  · exact log64 _ _ _ _ _
  · exact logComputeUnits _ _ _ _ _
  · exact logPubkey _ _ _ _ _
  · exact logData _ _ _ _ _
  · exact memcpy _ _ _ _ _
  · exact memmove _ _ _ _ _
  · exact memcmp _ _ _ _ _
  · exact memset _ _ _ _ _
  · exact hash Refine.sha256_size _ _ _ _ _
  · exact hash keccak_size _ _ _ _ _
  · exact hash sha512_size _ _ _ _ _
  · exact secp256k1Recover _ _ _ _ _
  · exact curveValidatePoint _ _ _ _ _
  · exact curveGroupOp _ _ _ _ _
  · exact curveMultiscalarMul _ _ _ _ _
  · exact curveDecompress _ _ _ _ _
  · exact curvePairingMap _ _ _ _ _
  · exact altBn128GroupOp _ _ _ _ _
  · exact altBn128Compression _ _ _ _ _
  · exact poseidon _ _ _ _ _
  · exact bigModExp _ _ _ _ _
  · exact createProgramAddress _ _ _ _ _
  · exact tryFindProgramAddress _ _ _ _ _
  · exact getClock _ _ _ _ _
  · exact getEpochSchedule _ _ _ _ _
  · exact getRent _ _ _ _ _
  · exact getLastRestartSlot _ _ _ _ _
  · exact getSysvar _ _ _ _ _
  · exact getEpochRewards sound _ _ _ _ _
  · exact getEpochStake _ _ _ _ _
  · exact getStackHeight _ _ _ _ _
  · exact getReturnData _ _ _ _ _
  · exact setReturnData _ _ _ _ _
  · exact getProcessedSiblingInstruction _ _ _ _ _
  · exact invokeSigned older flat _ _ _ _ _ _ _
  · exact invokeSigned older flat _ _ _ _ _ _ _

end Safe

/-- **What the calls of a run see beside the machine** is what it saw at first, but for the transaction and the allocator's mark. -/
def Course.Sees (c : Course) (e : InvokeCtx) : Prop := ∃ h t, e = { c.ctx with heapSz := h, txn := t }

/-- The hash that the sysvar of the epoch's rewards has is one of 32 bytes. The runtime decodes its sysvars from accounts, and there it is so. -/
def Course.Hashed (c : Course) : Prop := ∀ r, c.env.sysvars.epochRewards = some r → r.parentBlockhash.size = 32

/-- **When a function of the runtime comes back, the memory has one input region still**, laid out as before, and what the calls see is the same but for the transaction and the allocator's mark. -/
theorem handler_one (c : Course) (o : c.Older) (r : c.Hashed) (flat : Cpi.flatRegions c.sr.regions = true) {key : UInt32} {s s' : VmState} {e e' : InvokeCtx} (one : One s.mem) (sees : c.Sees e) (h : c.handler key s e = ⟨.ok (), s', e'⟩) :
    One s'.mem ∧ c.Sees e' ∧ s'.mem.rodata.size = s.mem.rodata.size ∧ s'.mem.heap.size = s.mem.heap.size ∧ (inputOf_ s'.mem).size = (inputOf_ s.mem).size := by
  unfold Course.handler syscallHandler at h
  dsimp only at h
  split at h
  · cases h
  rename_i name _
  split at h
  · cases h
  rename_i sc hsc
  have mem : (sc |> fun sc => ∃ n, (n, sc) ∈ Sys.table (executeInstrN c.n c.env)) := by
    unfold Sys.byName? at hsc
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hsc
    exact ⟨p.1, List.mem_of_find?_eq_some hp⟩
  obtain ⟨n, mem⟩ := mem
  have k := Safe.every (L := s.mem) (e₀ := c.ctx) o.vas flat r (executeInstrN c.n c.env) mem (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat
  unfold Sys.invoke at h
  dsimp only at h
  rcases hr : (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat).run.run { vm := s, ctx := e, memCfg := c.rp.program.memCfg } with ⟨x, t⟩
  rw [hr] at h
  cases x with
  | error x => cases h
  | ok x =>
    obtain ⟨q, -⟩ := k { vm := s, ctx := e, memCfg := c.rp.program.memCfg } _ _ ⟨o.lower.vas, .refl _, sees⟩ hr
    cases h
    have sh := q.shape
    have one0 : One { s.mem with resizeDelta := t.vm.mem.resizeDelta } := ⟨one.input, one.roSize, one.stackSize, one.heapSize, one.inputSize⟩
    refine ⟨one0.of_shape sh, q.ctx, sh.rodata, sh.heap, ?_⟩
    have := sh.size (.input 0)
    have e1 : ∀ m : Memory, m.bytes (.input 0) = inputOf_ m := fun _ => rfl
    rw [e1, e1] at this; exact this

#assert_std_axioms handler_one
end SolanaLift.Ran
