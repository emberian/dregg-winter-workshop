-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SolanaRecordsWprg
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs
import Dreggference.Evm.KeccakSlabBinding
import Dreggference.Evm.KeccakSlabConstraints
import Dreggference.Evm.Erc8551Envelope
import Dreggference.Evm.Erc8551Meaning
import Dreggference.Evm.P3AirInvoke

/-!
# Jaune Acceptance Soundness Bridge for `KeccakSlabVerifierJ128` + `KeccakSlabPcs` + `WhirOrderGate`

Closes the end-to-end Jaune execution soundness chain from the compiled EVM bytecode of
`KeccakSlabVerifierJ128` (`EvmJohnson128`, tier 4) and `KeccakSlabPcs` (`pcsVerify`) through
`V_solana_records_wprg` (`SolanaRecordsWprg`) into `WhirOrderGate` and `OrderEscrow`:

* `keccakSlabVerifierJ128_accepts_sound`: of the compiled bytes of `keccakSlabVerifierJ128`
  and `keccakSlabPcsProg` (`keccakSlabVerifierJ128_refines`, `keccakSlabPcsProg_refines`),
  any finishing Jaune `Frame.run` of `verifyReceipt(vkDigest, statementsRoot, envelope)`
  establishes:
  1. `Bound ctx.calldata` (`keccak256(vkPayload) = vkDigest` and `rootOf(pubBlock) = statementsRoot`),
  2. `slot ctx s.world slotPcs ≠ 0` (the PCS contract is initialized),
  3. `PcsAccepted s.world pcsCode`: the `STATICCALL` into `KeccakSlabPcs` executed
     `keccakSlabPcsProg.eval`, preserved the world, and returned `word 1`, and
  4. the verifier itself returned `abi [1]` and preserved `s.world`.
* `#tooth keccakSlabVerifierJ128_uninitialized_reverts`: when `slot ctx s.world slotPcs = 0`,
  compiled `keccakSlabVerifierJ128` `verifyReceipt` never finishes.
* `keccakSlabVerifierJ128_constraints_sound`: packages the tier-4 (`EvmJohnson128`) compiled
  `WPRG` constraint evaluation soundness (`KeccakSlab.Run.weights_evaluated`,
  `KeccakSlab.Run.const_evaluated`, `Dsig.Verifier.WordRowsSpec.weight_mle`).
* `accepted_j128_records_ok`: what the proof in a call that the gate accepted showed (`Shown`): the circuit's key and public words, for which a
  trace is a statement that holds, or a Keccak-256 collision in the envelope of that call.
* `whirOrderGate_j128_outcome`, `whirOrderGate_j128_grounded_reached`, `whirOrderGate_j128_settled_grounded`: the gate's theorems over this
  verifier: every root that it marks was shown by a call that it was sent, and a settled order's record is under one.
* `whirOrderGate_j128_settled_anchored_or_false`: that root is of an authorized batch whose anchor was
  registered on-chain by `p.anchorAuthority` (`setAnchor`); or one of the calls has a Keccak-256 collision
  in its envelope, or a second opening of an authorized anchor digest; or it is a `FalseProof`.
* `whirOrderGate_j128_settled_anchored`: without the last case, when the proof system is sound on the calls that were sent (`ExtractsOn`).

**That a `FalseProof` is hard to make is the proof system's soundness, and it is not proved here.** `PcsAccepted` says that the commitment's contract ran and
answered 1, on call data made from some memory: that it is the memory which the verifier's own checks left is in `WhirOrderGate.AcceptedBy`, the run of the whole
verifier, so `Opened` has both. No theorem goes from that answer to a trace: `accepts_bound` and the evaluation of the constraints are about what the bytes compute,
and the distance of the committed word, the sumcheck and the Fiat-Shamir challenges are not joined to them. And a pinned batch is whatever the
maker of the key pinned (`SolanaRecordsWprg`).
-/

namespace Dreggference.Evm.KeccakSlab.Sound

open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.KeccakSlab Dreggference.Evm.KeccakSlab.Pcs
open Dreggference.Evm.KeccakSlab.Binding (range wordAt' keyLength blockLength Bound Fin fin_halt fin_rev
  Ev ev_push ev_ld ev_add ev_shr ev_shl ev_eq ev_lt ev_isz store copy reject_sound need_sound
  parse_sound bind_sound selector val_off rd_word)
open Dreggference.Evm.ViewCall (HaltOk upd rd rd_upd_same)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip hoare_halt IsRevertOrHalt)
open Dreggference.Evm.Wp (slot keccakNat abi callInput callInput_length pad32 Ran)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Dreggference.Evm.P3OrdinaryRun (val val_word val_congr rd_split rd_congr upd_apart)
open Dreggference.Evm.Erc8551.Verifier (blockBytes rootOf toNat_pad word_toNat keccak_lt
  envKey envBlock Carries RunsCode input_words carries_key carries_block Backed)
open Dreggference.Evm.WhirOrderGate (Params depth climbs Grounded AnchorsIn Reached Deployed)
open Dreggference.Evm.SolanaRecordsWprg (RecordsConfig recordsWprg recordsVkPayload vkDigest
  recordsPublicPairs recordsPublicWords recordsStatementsRoot solanaRecordsCircuit
  RecordsStatementOk solanaRecordsCircuit_sound FinalizedRecords finalizedRecords_of_slotReceipt
  recordsPublicPairs_eq_gate recordsStatementsRoot_eq_gate recordsPublicPairs_values
  AnchoredBatch AnchorsBackedBy SecondOpening records_member_or_second_opening traceCheck recordsWitnessInputs sat_of_traceCheck)

set_option autoImplicit false

/-! ## 1. Exit Predicates & Non-Finishing Reflection -/

/-- Predicate on a finished Jaune frame exit's output bytes and final world (true on revert/halt/fault). -/
def FinOut (P : Bytes → World → Prop) : Except Fault Frame.Exit → Prop
  | .ok (.finished o t) => P o t.world
  | _ => True

theorem finOut_halt {P : Bytes → World → Prop} : HaltOk (FinOut P) := fun _ _ => trivial

theorem finOut_rev {P : Bytes → World → Prop} (o : Except Fault Frame.Exit) (h : IsRevertOrHalt o) :
    FinOut P o := by
  cases o with
  | error _ => trivial
  | ok e => cases e <;> first | trivial | exact h.elim

theorem finOut_obs {P : Bytes → World → Prop} :
    ∀ e₁ e₂, ExitObsEq e₁ e₂ → FinOut P e₂ → FinOut P e₁ := by
  intro e₁ e₂ h g
  cases e₁ with
  | error _ => trivial
  | ok x =>
    cases e₂ with
    | error _ => cases x <;> first | trivial | exact h.elim
    | ok y =>
      cases x with
      | reverted _ _ => trivial
      | halted _ _ => trivial
      | finished o₁ s₁ =>
        cases y with
        | reverted _ _ => exact h.elim
        | halted _ _ => exact h.elim
        | finished o₂ s₂ =>
          obtain ⟨ho, hs⟩ := h
          show P o₁ s₁.world
          rw [ho, hs.world]
          exact g

theorem fin_false_to_finOut {P : Bytes → World → Prop} {o : Except Fault Frame.Exit}
    (h : Fin False o) : FinOut P o := by
  cases o with
  | error _ => trivial
  | ok e =>
    cases e with
    | finished _ _ => exact h.elim
    | reverted _ _ => trivial
    | halted _ _ => trivial

/-- Every `.halt` in the statement is `.revertOp` or `.invalid` (never `.stop` or `.returnOp`). -/
def noFinish : EvmStmt → Bool
  | .skip => true
  | .prim _ => true
  | .halt .stop => false
  | .halt .returnOp => false
  | .halt .revertOp => true
  | .halt .invalid => true
  | .seq a b => noFinish a && noFinish b
  | .ifNz a b => noFinish a && noFinish b
  | .whileNz a b => noFinish a && noFinish b
  | .callFn _ => true

theorem evalPrimOp_noFinish {C : Prop} (hidden : Nat) (p : PrimOp) (ctx : CallContext) (s : Frame.State)
    {out : Except Fault Frame.Exit} (h : evalPrimOp hidden p ctx s = .halt out) :
    KeccakSlab.Binding.Fin C out := by
  unfold evalPrimOp at h
  split at h
  · cases h; trivial
  · rename_i n _
    split at h
    · rename_i o hr
      cases h
      have key : ∀ pc r, NextOp.step ⟨0, ctx, padHiddenStack hidden s⟩ n = Step.ofHalt pc r → KeccakSlab.Binding.Fin C out := fun pc r e => by
        unfold runNextOpJaune at hr
        rw [e] at hr
        cases r with
        | error x => obtain ⟨reason, t⟩ := x; cases hr; trivial
        | ok _ => cases hr
      cases n with
      | message x => exact P3OrdinaryFetch.halt_of_message fin_halt (fun _ => trivial) hr
      | push _ _ => exact key _ _ rfl
      | plain _ => exact key _ _ rfl
      | dupn _ => exact key _ _ rfl
      | swapn _ => exact key _ _ rfl
      | exchange _ => exact key _ _ rfl
    · cases h

theorem stepGlueIszero_noFinish {C : Prop} {ctx : CallContext} {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueIszero ctx s = .error e) : KeccakSlab.Binding.Fin C (.ok e) := by
  unfold stepGlueIszero at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

theorem stepGluePush2_noFinish {C : Prop} {s : Frame.State} {w : U256} {e : Frame.Exit}
    (h : stepGluePush2 s w = .error e) : KeccakSlab.Binding.Fin C (.ok e) := by
  unfold stepGluePush2 at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

theorem stepGlueJumpdest_noFinish {C : Prop} {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJumpdest s = .error e) : KeccakSlab.Binding.Fin C (.ok e) := by
  unfold stepGlueJumpdest at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

theorem stepGlueJump_noFinish {C : Prop} {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJump s = .error e) : KeccakSlab.Binding.Fin C (.ok e) := by
  unfold stepGlueJump at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

theorem stepGlueJumpi_noFinish {C : Prop} {s : Frame.State} {e : Frame.Exit}
    (h : stepGlueJumpi s = .error e) : KeccakSlab.Binding.Fin C (.ok e) := by
  unfold stepGlueJumpi at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

theorem noFinish_while {C : Prop} {ctx : CallContext}
    {evalCond evalBody : Frame.State → StmtResult} {hidden : Nat}
    (hc : ∀ s o, evalCond s = .halt o → Fin C o)
    (hb : ∀ s o, evalBody s = .halt o → Fin C o) :
    ∀ (fuel : Nat) (s : Frame.State) (o : Except Fault Frame.Exit),
      evalWhileLoop ctx evalCond evalBody hidden fuel s = .halt o → Fin C o
  | 0, _, _, h => by unfold evalWhileLoop at h; cases h; trivial
  | fuel + 1, s, o, h => by
    unfold evalWhileLoop at h
    cases h1 : stepGlueJumpdest (padHiddenStack hidden s) with
    | error e => (rw [h1] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h1
    | ok sJd =>
      (rw [h1] at h; try dsimp only at h)
      cases h2 : evalCond (stripHiddenStack hidden sJd) with
      | halt r => (rw [h2] at h; try dsimp only at h); cases h; exact hc _ _ h2
      | cont sCond =>
        (rw [h2] at h; try dsimp only at h)
        cases h3 : stepGlueIszero ctx (padHiddenStack hidden sCond) with
        | error e => (rw [h3] at h; try dsimp only at h); cases h; exact stepGlueIszero_noFinish h3
        | ok sIz =>
          (rw [h3] at h; try dsimp only at h)
          cases h4 : stepGluePush2 sIz 0 with
          | error e => (rw [h4] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h4
          | ok sP2 =>
            (rw [h4] at h; try dsimp only at h)
            cases h5 : stepGlueJumpi sP2 with
            | error e => (rw [h5] at h; try dsimp only at h); cases h; exact stepGlueJumpi_noFinish h5
            | ok pJi =>
              (rw [h5] at h; try dsimp only at h)
              rcases pJi with ⟨izCond, sJi⟩
              dsimp only at h
              split at h
              · cases h6 : evalBody (stripHiddenStack hidden sJi) with
                | halt r => (rw [h6] at h; try dsimp only at h); cases h; exact hb _ _ h6
                | cont sAfter =>
                  (rw [h6] at h; try dsimp only at h)
                  cases h7 : stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                  | error e => (rw [h7] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h7
                  | ok sBackP2 =>
                    (rw [h7] at h; try dsimp only at h)
                    cases h8 : stepGlueJump sBackP2 with
                    | error e => (rw [h8] at h; try dsimp only at h); cases h; exact stepGlueJump_noFinish h8
                    | ok sBack =>
                      (rw [h8] at h; try dsimp only at h)
                      exact noFinish_while hc hb fuel _ _ h
              · cases h9 : stepGlueJumpdest sJi with
                | error e => (rw [h9] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h9
                | ok sExit => (rw [h9] at h; try dsimp only at h); cases h

/-- A statement (and function table) with no `STOP` or `RETURN` never exits with `.finished`. -/
theorem noFinish_sound {C : Prop} (fns : Array EvmFn) (ctx : CallContext)
    (hf : fns.all (fun f => noFinish f.body) = true) :
    ∀ (rank : Nat) (stmt : EvmStmt), noFinish stmt = true →
      ∀ (hidden : Nat) (s : Frame.State) (o : Except Fault Frame.Exit),
        evalStmt fns ctx rank stmt hidden s = .halt o → Fin C o := by
  have hfn : ∀ (i : Nat) (fn : EvmFn), fns[i]? = some fn → noFinish fn.body = true := fun i fn h => by
    rw [Array.all_eq_true] at hf
    obtain ⟨hi, e⟩ := Array.getElem?_eq_some_iff.mp h
    have := hf i hi
    rwa [e] at this
  intro rank
  induction rank using Nat.strongRecOn with
  | ind rank ih =>
    intro stmt
    induction stmt with
    | skip => intro _ _ _ _ h; unfold evalStmt at h; cases h
    | prim p => intro _ hidden s o h; unfold evalStmt at h; exact evalPrimOp_noFinish hidden p ctx s h
    | halt hop =>
      intro hnf hidden s o h
      unfold evalStmt at h
      cases hop with
      | stop => cases hnf
      | returnOp => cases hnf
      | revertOp => injection h with h; rw [← h]; exact fin_rev _ (P3AirFinish.revert_any s)
      | invalid => injection h with h; rw [← h]; trivial
    | seq a b iha ihb =>
      intro hnf hidden s o h
      simp only [noFinish, Bool.and_eq_true] at hnf
      unfold evalStmt at h
      cases ha : evalStmt fns ctx rank a hidden s with
      | halt r => (rw [ha] at h; try dsimp only at h); cases h; exact iha hnf.1 hidden s _ ha
      | cont m => (rw [ha] at h; try dsimp only at h); exact ihb hnf.2 hidden m o h
    | ifNz t e iht ihe =>
      intro hnf hidden s o h
      simp only [noFinish, Bool.and_eq_true] at hnf
      unfold evalStmt at h
      cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
      | error ex => (rw [h1] at h; try dsimp only at h); cases h; exact stepGlueIszero_noFinish h1
      | ok sIz =>
        (rw [h1] at h; try dsimp only at h)
        cases h2 : stepGluePush2 sIz 0 with
        | error ex => (rw [h2] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h2
        | ok sP2 =>
          (rw [h2] at h; try dsimp only at h)
          cases h3 : stepGlueJumpi sP2 with
          | error ex => (rw [h3] at h; try dsimp only at h); cases h; exact stepGlueJumpi_noFinish h3
          | ok pJi =>
            (rw [h3] at h; try dsimp only at h)
            rcases pJi with ⟨izCond, sJi⟩
            dsimp only at h
            split at h
            · cases ht : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
              | halt r => (rw [ht] at h; try dsimp only at h); cases h; exact iht hnf.1 hidden _ _ ht
              | cont sThen =>
                (rw [ht] at h; try dsimp only at h)
                cases h4 : stepGluePush2 (padHiddenStack hidden sThen) 0 with
                | error ex => (rw [h4] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h4
                | ok sJp2 =>
                  (rw [h4] at h; try dsimp only at h)
                  cases h5 : stepGlueJump sJp2 with
                  | error ex => (rw [h5] at h; try dsimp only at h); cases h; exact stepGlueJump_noFinish h5
                  | ok sJmp =>
                    (rw [h5] at h; try dsimp only at h)
                    cases h6 : stepGlueJumpdest sJmp with
                    | error ex => (rw [h6] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h6
                    | ok sJoin => (rw [h6] at h; try dsimp only at h); cases h
            · cases h4 : stepGlueJumpdest sJi with
              | error ex => (rw [h4] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h4
              | ok sElse0 =>
                (rw [h4] at h; try dsimp only at h)
                cases he : evalStmt fns ctx rank e hidden (stripHiddenStack hidden sElse0) with
                | halt r => (rw [he] at h; try dsimp only at h); cases h; exact ihe hnf.2 hidden _ _ he
                | cont sElse1 =>
                  (rw [he] at h; try dsimp only at h)
                  cases h5 : stepGlueJumpdest (padHiddenStack hidden sElse1) with
                  | error ex => (rw [h5] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h5
                  | ok sJoin => (rw [h5] at h; try dsimp only at h); cases h
    | whileNz c b ihc ihb =>
      intro hnf hidden s o h
      simp only [noFinish, Bool.and_eq_true] at hnf
      unfold evalStmt at h
      exact noFinish_while (ihc hnf.1 hidden) (ihb hnf.2 hidden) _ s o h
    | callFn idx =>
      intro _ hidden s o h
      unfold evalStmt at h
      cases rank with
      | zero => cases h; trivial
      | succ r =>
        dsimp only at h
        split at h
        · rename_i hlt
          cases hget : fns[idx]? with
          | none => (rw [hget] at h; try dsimp only at h); cases h; trivial
          | some fn =>
            (rw [hget] at h; try dsimp only at h)
            cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
            | error ex => (rw [h1] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h1
            | ok s1 =>
              (rw [h1] at h; try dsimp only at h)
              cases h2 : stepGluePush2 s1 0 with
              | error ex => (rw [h2] at h; try dsimp only at h); cases h; exact stepGluePush2_noFinish h2
              | ok s2 =>
                (rw [h2] at h; try dsimp only at h)
                cases h3 : stepGlueJump s2 with
                | error ex => (rw [h3] at h; try dsimp only at h); cases h; exact stepGlueJump_noFinish h3
                | ok s3 =>
                  (rw [h3] at h; try dsimp only at h)
                  cases h4 : stepGlueJumpdest s3 with
                  | error ex => (rw [h4] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h4
                  | ok s4 =>
                    (rw [h4] at h; try dsimp only at h)
                    cases h5 : evalStmt fns ctx idx fn.body (hidden + 1 + s.machine.stack.length) (setStateStack s4 []) with
                    | halt r => (rw [h5] at h; try dsimp only at h); cases h; exact ih idx hlt fn.body (hfn idx fn hget) _ _ _ h5
                    | cont sRet =>
                      (rw [h5] at h; try dsimp only at h)
                      cases h6 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
                      | error ex => (rw [h6] at h; try dsimp only at h); cases h; exact stepGlueJump_noFinish h6
                      | ok s5 =>
                        (rw [h6] at h; try dsimp only at h)
                        cases h7 : stepGlueJumpdest s5 with
                        | error ex => (rw [h7] at h; try dsimp only at h); cases h; exact stepGlueJumpdest_noFinish h7
                        | ok s6 => (rw [h7] at h; try dsimp only at h); cases h
        · cases h; trivial

/-! ## 2. Stack & World Preservation of `frontRun` and `keccakSlabPcsProg` -/

theorem callFn_stack {fns : Array EvmFn} {ctx : CallContext} {rank idx hidden : Nat}
    {s t : Frame.State} (h : evalStmt fns ctx rank (.callFn idx) hidden s = .cont t) :
    t.machine.stack = s.machine.stack := by
  unfold evalStmt at h
  cases rank with
  | zero => cases h
  | succ r =>
    dsimp only at h
    split at h
    · cases hfn : fns[idx]? with
      | none => (rw [hfn] at h; try dsimp only at h); cases h
      | some fn =>
        (rw [hfn] at h; try dsimp only at h)
        cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 <;> (rw [h1] at h; try dsimp only at h) <;> try cases h
        cases h2 : stepGluePush2 _ 0 <;> (rw [h2] at h; try dsimp only at h) <;> try cases h
        cases h3 : stepGlueJump _ <;> (rw [h3] at h; try dsimp only at h) <;> try cases h
        cases h4 : stepGlueJumpdest _ <;> (rw [h4] at h; try dsimp only at h) <;> try cases h
        cases h5 : evalStmt fns ctx idx fn.body _ _ <;> (rw [h5] at h; try dsimp only at h) <;> try cases h
        cases h6 : stepGlueJump _ <;> (rw [h6] at h; try dsimp only at h) <;> try cases h
        cases h7 : stepGlueJumpdest _ <;> (rw [h7] at h; try dsimp only at h) <;> try cases h
        rfl
    · cases h

theorem seq_stack_preserve {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {a b : EvmStmt}
    (ha : ∀ s t, evalStmt fns ctx rank a hidden s = .cont t → t.machine.stack = s.machine.stack)
    (hb : ∀ s t, evalStmt fns ctx rank b hidden s = .cont t → t.machine.stack = s.machine.stack)
    {s t : Frame.State} (h : evalStmt fns ctx rank (.seq a b) hidden s = .cont t) :
    t.machine.stack = s.machine.stack := by
  unfold evalStmt at h
  cases h1 : evalStmt fns ctx rank a hidden s with
  | halt _ => rw [h1] at h; cases h
  | cont m => rw [h1] at h; exact (hb m t h).trans (ha s m h1)

theorem seqList_stack {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} :
    ∀ {l : List EvmStmt},
      (∀ stmt ∈ l, ∀ s t, evalStmt fns ctx rank stmt hidden s = .cont t → t.machine.stack = s.machine.stack) →
      ∀ s t, evalStmt fns ctx rank (seqList l) hidden s = .cont t → t.machine.stack = s.machine.stack
  | [], _, s, t, h => by simp [seqList, evalStmt] at h; subst h; rfl
  | [a], hp, s, t, h => hp a List.mem_cons_self s t h
  | a :: b :: l, hp, s, t, h =>
      seq_stack_preserve (hp a List.mem_cons_self)
        (seqList_stack (l := b :: l) fun x hx => hp x (List.mem_cons_of_mem _ hx)) h

theorem frontRun_stack {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {s t : Frame.State} (h : evalStmt fns ctx rank frontRun hidden s = .cont t) :
    t.machine.stack = s.machine.stack :=
  seqList_stack (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ => callFn_stack) s t h

theorem verifierJ128_fns_opsPure :
    keccakSlabVerifierJ128.fns.all (fun f => P3AirInvoke.opsPure f.body) = true := by
  decide +kernel

theorem verifierJ128_fns_noFinish :
    keccakSlabVerifierJ128.fns.all (fun f => noFinish f.body) = true := by
  decide +kernel

theorem frontRun_opsPure : P3AirInvoke.opsPure frontRun = true := by decide
theorem frontRun_noFinish : noFinish frontRun = true := by decide

theorem pcsMain_opsPure : P3AirInvoke.opsPure keccakSlabPcsProg.main = true := by decide +kernel
theorem pcsFns_opsPure : keccakSlabPcsProg.fns.all (fun f => P3AirInvoke.opsPure f.body) = true := by decide +kernel

/-- Compiled `KeccakSlabPcs` executes only world-pure opcodes and leaves `world` unchanged. -/
theorem keccakSlabPcs_world {pcsCode : ByteArray} (hComp : keccakSlabPcsProg.compile = .ok pcsCode)
    {ctxP : CallContext} (hCode : ctxP.code = pcsCode) {sP : Frame.State} (hEmpty : sP.machine.stack = [])
    {oP : Bytes} {xP : Frame.State} (hRun : Frame.run ⟨0, ctxP, sP⟩ = .ok (.finished oP xP)) :
    xP.world = sP.world :=
  P3AirInvoke.run_world hComp pcsMain_opsPure pcsFns_opsPure hCode hEmpty hRun

/-- `frontRun` never finishes on its own, preserves `world`, and restores the empty local stack. -/
theorem frontRun_line {ctx : CallContext} {rank hidden : Nat} {w : World} {F : Nat → UInt8}
    {P : Bytes → World → Prop} :
    EvmHoare keccakSlabVerifierJ128.fns ctx rank hidden (Line w F [])
      (fun t => ∃ G, Line w G [] t) (FinOut P) frontRun := by
  intro s hs
  cases h : evalStmt keccakSlabVerifierJ128.fns ctx rank frontRun hidden s with
  | halt o =>
    exact fin_false_to_finOut (noFinish_sound keccakSlabVerifierJ128.fns ctx verifierJ128_fns_noFinish
      rank frontRun frontRun_noFinish hidden s o h)
  | cont t =>
    have hw : t.world = s.world := by
      have hp := Tactics.stmtWorldPure_sound (ctx := ctx) (hidden := hidden)
        (P3AirInvoke.opsPure_world keccakSlabVerifierJ128.fns verifierJ128_fns_opsPure rank frontRun frontRun_opsPure) s
      rw [h] at hp
      exact hp
    exact ⟨mb t.machine.memory, hw.trans hs.1, rfl, by rw [frontRun_stack h]; exact hs.2.2⟩

/-! ## 3. Straight-Line `pcsCallData`, `callPcs`, and `returnWords [1]` -/

theorem ev_add_mod {cd : Bytes} {F : Nat → UInt8} {a b : EvmStmt} {x y : Nat}
    (ha : Ev cd F a x) (hb : Ev cd F b y) : Ev cd F (eAdd a b) ((x + y) % 2 ^ 256) := fun st => by
  show (prun cd b (F, st)).bind (fun σ => (prun cd a σ).bind _) = _
  rw [hb st]
  show (prun cd a (F, y :: st)).bind _ = _
  rw [ha (y :: st)]
  rfl

theorem mstore_any {cd : Bytes} {F : Nat → UInt8} {a e : EvmStmt} {addr v : Nat}
    (ha : Ev cd F a addr) (he : Ev cd F e v) (st : List Nat) :
    prun cd (mstore a e) (F, st) = some (upd F addr (word v), st) := by
  show (prun cd e (F, st)).bind (fun σ => (prun cd a σ).bind _) = _
  rw [he st]
  show (prun cd a (F, v :: st)).bind _ = _
  rw [ha (v :: st)]
  rfl

theorem mcopy_run {cd : Bytes} {F : Nat → UInt8} {d s n : EvmStmt} {a o k : Nat}
    (hd : Ev cd F d a) (hs : Ev cd F s o) (hn : Ev cd F n k) (st : List Nat) :
    prun cd (mcopy d s n) (F, st) = some (upd F a (rd F o k), st) := by
  show (prun cd n (F, st)).bind (fun σ => (prun cd s σ).bind fun σ => (prun cd d σ).bind _) = _
  rw [hn st]
  show (prun cd s (F, k :: st)).bind (fun σ => (prun cd d σ).bind _) = _
  rw [hs]
  show (prun cd d (F, o :: k :: st)).bind _ = _
  rw [hd]
  rfl

theorem prun_seq {cd : Bytes} {a b : EvmStmt} {σ₀ σ₁ σ₂ : (Nat → UInt8) × List Nat}
    (ha : prun cd a σ₀ = some σ₁) (hb : prun cd b σ₁ = some σ₂) :
    prun cd (.seq a b) σ₀ = some σ₂ := by
  show (prun cd a σ₀).bind (prun cd b) = some σ₂
  rw [ha, Option.bind_some, hb]

theorem pcsCallData_run (cd : Bytes) (F : Nat → UInt8) :
    ∃ G, prun cd pcsCallData (F, []) = some (G, []) := by
  have pw : ∀ x : Word, pushWord x = pushNat x.toNat := fun x => by
    unfold pushNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold pcsCallData stateAt
  simp only [seqList, pw]
  apply Exists.intro
  refine prun_seq (store (by decide) (ev_push (BitVec.isLt _)) []) ?_
  refine prun_seq (prun_seq (mcopy_run (ev_push (by decide)) (ev_push (by decide)) (ev_push (by decide)) [])
    (prun_seq (store (by decide) (ev_ld (by decide) rfl) [])
      (prun_seq (store (by decide) (ev_ld (by decide) rfl) []) (store (by decide) (ev_ld (by decide) rfl) [])))) ?_
  refine prun_seq (store (by decide) (ev_push (by decide)) []) ?_
  refine prun_seq (store (by decide) (ev_ld (by decide) rfl) []) ?_
  refine prun_seq (mstore_any (ev_add_mod (ev_push (by decide)) (ev_ld (by decide) rfl)) (ev_push (by decide)) []) ?_
  refine prun_seq (copy (ev_push (by decide)) (ev_ld (by decide) rfl) (ev_ld (by decide) rfl) []) ?_
  exact store (by decide) (ev_add_mod (ev_push (by decide))
    (ev_shl (ev_shr (ev_add_mod (ev_ld (by decide) rfl) (ev_push (by decide))) (by decide)) (by decide))) []

theorem rd_drop (F : Nat → UInt8) (a m n : Nat) (h : m ≤ n) :
    rd F (a + m) (n - m) = (rd F a n).drop m := by
  have e := rd_split F a m (n - m)
  rw [show m + (n - m) = n by omega] at e
  rw [e, List.drop_left' (by simp [rd])]

/-- When memory at `0x0c00` was zeroed before `STATICCALL` and `oP.take 32` was copied there,
reading back the 256-bit word `1` at `0x0c00` forces `32 ≤ oP.length` and `oP.take 32 = word 1`. -/
theorem ret_word_one {G : Nat → UInt8} {oP : Bytes}
    (h : val (upd (upd G 0x0c00 (word 0)) 0x0c00 (oP.take 32)) 0x0c00 = 1) :
    32 ≤ oP.length ∧ oP.take 32 = word 1 := by
  let G0 := upd G 0x0c00 (word 0)
  let b := oP.take 32
  have hbl : b.length ≤ 32 := List.length_take_le 32 oP
  have hrd : rd (upd G0 0x0c00 b) 0x0c00 32 = b ++ List.replicate (32 - b.length) 0 := by
    have two := rd_split (upd G0 0x0c00 b) 0x0c00 b.length (32 - b.length)
    rw [show b.length + (32 - b.length) = 32 by omega] at two
    rw [two]
    have h1 : rd (upd G0 0x0c00 b) 0x0c00 b.length = b := rd_upd_same G0 0x0c00 b
    have h2 : rd (upd G0 0x0c00 b) (0x0c00 + b.length) (32 - b.length) = List.replicate (32 - b.length) 0 := by
      rw [rd_congr (F := G0) (fun k hk _ => upd_apart G0 0x0c00 b (.inr hk))]
      rw [rd_drop G0 0x0c00 b.length 32 hbl, rd_word G 0x0c00 0]
      rw [show word 0 = List.replicate 32 0 by decide, List.drop_replicate]
    rw [h1, h2]
  have hv : Bytes.toNat b * 256 ^ (32 - b.length) = 1 := by
    have h' : Bytes.toNat (rd (upd G0 0x0c00 b) 0x0c00 32) = 1 := h
    rwa [hrd, toNat_pad] at h'
  have hk0 : 32 - b.length = 0 := by
    cases hk : 32 - b.length with
    | zero => rfl
    | succ m =>
      rw [hk, Nat.pow_succ, ← Nat.mul_assoc] at hv
      omega
  have hlen32 : b.length = 32 := by omega
  have hlenO : 32 ≤ oP.length := by
    have : min 32 oP.length = 32 := by simpa [b, List.length_take] using hlen32
    omega
  rw [hk0, Nat.pow_zero, Nat.mul_one] at hv
  exact ⟨hlenO, by rw [← hv, word_toNat hlen32]⟩

/-- The `KeccakSlabPcs` contract is deployed at whatever non-zero address `slotPcs` holds. -/
structure PcsDeployed (ctx : CallContext) (w : World) (pcsCode : ByteArray) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  compiled : keccakSlabPcsProg.compile = .ok pcsCode
  code : slot ctx w slotPcs ≠ 0 →
    (Jaune.State.get w.state (Nat.toU256 (slot ctx w slotPcs)).toAddress).code = pcsCode
  plain : getDelegatedCodeAddress pcsCode = none
  notPrecompile : slot ctx w slotPcs ≠ 0 →
    ¬ ctx.block.rules.isPrecompile (Nat.toU256 (slot ctx w slotPcs)).toAddress

/-- Compiled `KeccakSlabPcs` ran from world `w` on the exact `pcsVerify(uint256[64],bytes)` calldata
laid out by `pcsCallData` from the verifier's own calldata `cd`, returned `word 1` (`true`), and preserved `w`. -/
def PcsAccepted (cd : Bytes) (w : World) (pcsCode : ByteArray) : Prop :=
  ∃ (F G : Nat → UInt8) (ctxP : CallContext) (sP : Frame.State) (oP : Bytes) (xP xP' : Frame.State),
    prun cd pcsCallData (F, []) = some (G, []) ∧
    ctxP.calldata = rd G mFrontBig (val G rKt) ∧
    ctxP.code = pcsCode ∧ sP.machine.stack = [] ∧ sP.world = w ∧
    Frame.run ⟨0, ctxP, sP⟩ = .ok (.finished oP xP) ∧
    keccakSlabPcsProg.eval ctxP sP = .ok (.finished oP xP') ∧
    32 ≤ oP.length ∧ oP.take 32 = word 1 ∧ xP.world = w

theorem need_slot {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {F : Nat → UInt8} {P : Bytes → World → Prop}
    {key : EvmStmt} {k : Nat} (hk : Ev ctx.calldata F key k)
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => slot ctx w k ≠ 0 ∧ Line w F [] s) (FinOut P)
      (needF (eSload key) errProofFormat) := by
  unfold needF unlessDo eSload unOp
  refine hoare_seq (hoare_seq (prun_sound finOut_halt _ (hk []))
    (Wp.line_sload finOut_halt k [])) ?_
  refine hoare_weaken (P := Branch (fun t => slot ctx w k ≠ 0 ∧ Line w F [] t)
      (fun t => slot ctx w k = 0 ∧ Line w F [] t))
    (fun s hs => P3WideRead.branch_st (fun hc t ht => ⟨hc, ht⟩) (fun hc t ht => ⟨hc, ht⟩) hs)
    (fun _ h => h) (fun _ h => h)
    (hoare_if finOut_halt (fun s t ⟨hc, h⟩ k e => ⟨hc, line_stable w F [] s t h k e⟩)
      (hoare_skip fun _ h => h) ?_)
  intro s ⟨_, hs⟩
  exact hoare_weaken (fun _ h => h) (fun _ h => h.elim) (fun _ h => fin_false_to_finOut h)
    (hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push (by decide)) []))
      (hoare_weaken (fun _ h => h) (fun t ⟨_, hg, _⟩ => hg) (fun _ h => h)
        (hoare_callFn_ex (Pg := fun _ => False) fin_halt hr hf fun h => reject_sound _ _ h))) s hs

/-- Passing `needF (eSload (pushNat slotPcs)) errProofFormat` requires `slotPcs ≠ 0`. -/
theorem need_sload_pcs {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {F : Nat → UInt8} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => slot ctx w slotPcs ≠ 0 ∧ Line w F [] s) (FinOut P)
      (needF (eSload (pushNat slotPcs)) errProofFormat) :=
  need_slot (ev_push (by decide)) hf hr

/-- The revert-bubbling branch of `callPcs` never continues and never finishes. -/
theorem bubble_revert_hoare {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {P : Bytes → World → Prop} {Q : Frame.State → Prop}
    (hf : fns.all (fun f => noFinish f.body) = true) :
    EvmHoare fns ctx rank hidden (fun _ => True) Q (FinOut P)
      (seqList [returndataCopy (pushNat 0) (pushNat 0) eReturndataSize,
        eReturndataSize, pushNat 0, .halt .revertOp]) := by
  simp only [seqList]
  have h1 : noFinish (returndataCopy (pushNat 0) (pushNat 0) eReturndataSize) = true := by decide
  have h2 : noFinish eReturndataSize = true := by decide
  have h3 : noFinish (pushNat 0) = true := by decide
  have nfHoare : ∀ stmt, noFinish stmt = true →
      EvmHoare fns ctx rank hidden (fun _ => True) (fun _ => True) (FinOut P) stmt := fun stmt hnf s _ => by
    cases he : evalStmt fns ctx rank stmt hidden s with
    | cont _ => trivial
    | halt o => exact fin_false_to_finOut (noFinish_sound fns ctx hf rank stmt hnf hidden s o he)
  refine hoare_seq (nfHoare _ h1) (hoare_seq (nfHoare _ h2) (hoare_seq (nfHoare _ h3) ?_))
  exact hoare_halt fun s _ => finOut_rev _ (P3AirFinish.revert_any s)

/-- Passing `needF (eAnd (eGe eReturndataSize 32) (eEq (ld 0x0c00) 1)) errProofFormat` forces
`val H 0x0c00 = 1`. -/
theorem need_pcs_ret_one {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {H : Nat → UInt8} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank) :
    EvmHoare fns ctx rank hidden (Line w H [])
      (fun s => val H 0x0c00 = 1 ∧ Line w H [] s) (FinOut P)
      (needF (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (ld 0x0c00) (pushNat 1))) errProofFormat) := by
  unfold needF unlessDo eAnd eGe eIsZero eLt
  simp only [seqList]
  obtain ⟨b1, bit⟩ : ∃ b, b = if val H 0x0c00 = 1 then 1 else 0 := ⟨_, rfl⟩
  have hb1 : Ev ctx.calldata H (eEq (ld 0x0c00) (pushNat 1)) b1 := by
    rw [bit]; exact ev_eq (ev_ld (by decide) rfl) (ev_push (by decide))
  refine hoare_seq (M := fun s => ∃ v2, Line w H [v2 &&& b1] s) ?_ ?_
  · refine hoare_seq (prun_sound finOut_halt _ (hb1 [])) ?_
    refine hoare_seq (M := fun s => ∃ v2, Line w H [v2, b1] s) ?_ ?_
    · refine hoare_seq (M := fun s => ∃ c, Line w H [c, b1] s) ?_ (P3OrdinaryRun.hoare_ex fun c =>
        hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht⟩) (fun _ h => h)
          (prun_sound finOut_halt (.prim (.coreOp 0x15)) (σ := (H, (if c = 0 then 1 else 0) :: [b1])) rfl))
      refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := H) (show 32 < 2 ^ 256 by decide) [b1])) ?_
      refine hoare_seq (P3OrdinaryFetch.line_returndatasize finOut_halt [32, b1]) ?_
      refine P3OrdinaryRun.hoare_ex fun sz => ?_
      exact hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ht⟩) (fun _ h => h)
        (prun_sound finOut_halt (.prim (.coreOp 0x10)) (σ := (H, (if sz < 32 then 1 else 0) :: [b1])) rfl)
    · refine P3OrdinaryRun.hoare_ex fun v2 => ?_
      exact hoare_weaken (fun _ h => h) (fun t ht => ⟨v2, ht⟩) (fun _ h => h)
        (prun_sound finOut_halt (.prim (.coreOp 0x16)) (σ := (H, [v2 &&& b1])) rfl)
  · refine P3OrdinaryRun.hoare_ex fun v2 => ?_
    refine hoare_weaken (P := Branch (fun t => val H 0x0c00 = 1 ∧ Line w H [] t)
        (fun t => v2 &&& b1 = 0 ∧ Line w H [] t))
      (fun s hs => P3WideRead.branch_st (fun hc t ht => ⟨by
          refine Decidable.byContradiction fun hne => ?_
          have h0 : b1 = 0 := by simp [bit, hne]
          rw [h0, Nat.and_zero] at hc
          exact hc rfl, ht⟩)
        (fun hc t ht => ⟨hc, ht⟩) hs)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun s t ⟨hc, h⟩ k e => ⟨hc, line_stable w H [] s t h k e⟩)
        (hoare_skip fun _ h => h) ?_)
    intro s ⟨_, hs⟩
    exact hoare_weaken (fun _ h => h) (fun _ h => h.elim) (fun _ h => fin_false_to_finOut h)
      (hoare_seq (prun_sound fin_halt _ (store (by decide) (ev_push (by decide)) []))
        (hoare_weaken (fun _ h => h) (fun t ⟨_, hg, _⟩ => hg) (fun _ h => h)
          (hoare_callFn_ex (Pg := fun _ => False) fin_halt hr hf fun h => reject_sound _ _ h))) s hs

/-- The deployed PCS ran on exactly these bytes and returned one. -/
def PacketAccepted (packet : Bytes) (w : World) (pcsCode : ByteArray) : Prop :=
  ∃ (ctxP : CallContext) (sP : Frame.State) (oP : Bytes) (xP xP' : Frame.State),
    ctxP.calldata = packet ∧ ctxP.code = pcsCode ∧ sP.machine.stack = [] ∧ sP.world = w ∧
    Frame.run ⟨0, ctxP, sP⟩ = .ok (.finished oP xP) ∧
    keccakSlabPcsProg.eval ctxP sP = .ok (.finished oP xP') ∧
    32 ≤ oP.length ∧ oP.take 32 = word 1 ∧ xP.world = w

theorem invokePcs_sound {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {G : Nat → UInt8} {pcsCode : ByteArray} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank)
    (hnf : fns.all (fun f => noFinish f.body) = true)
    (hpcs : PcsDeployed ctx w pcsCode) (hInit : slot ctx w slotPcs ≠ 0) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => PacketAccepted (rd G mFrontBig (val G rKt)) w pcsCode ∧ ∃ H, Line w H [] s)
      (FinOut P) invokePcs := by
  unfold invokePcs
  simp only [seqList]
  let G0 := upd G 0x0c00 (word 0)
  refine hoare_seq (prun_sound finOut_halt _ (store (cd := ctx.calldata) (F := G) (by decide) (ev_push (by decide)) [])) ?_
  -- Push the 6 STATICCALL arguments in reverse: 32, 0x0c00, ld rKt, mFrontBig, sload slotPcs, gas
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show 32 < 2 ^ 256 by decide) [])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show 0x0c00 < 2 ^ 256 by decide) [32])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (ev_ld (cd := ctx.calldata) (F := G0) (show rKt < 2 ^ 256 by decide) rfl [0x0c00, 32])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show mFrontBig < 2 ^ 256 by decide) [val G0 rKt, 0x0c00, 32])) ?_
  refine hoare_seq (hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show slotPcs < 2 ^ 256 by decide) [mFrontBig, val G0 rKt, 0x0c00, 32]))
    (Wp.line_sload finOut_halt slotPcs [mFrontBig, val G0 rKt, 0x0c00, 32])) ?_
  refine hoare_seq (P3OrdinaryFetch.line_gas finOut_halt [slot ctx w slotPcs, mFrontBig, val G0 rKt, 0x0c00, 32]) ?_
  refine P3OrdinaryRun.hoare_ex fun g => ?_
  -- Execute STATICCALL (0xfa)
  refine hoare_seq (P3AirInvoke.line_call finOut_halt (fun _ => trivial) hpcs.stateGas g (slot ctx w slotPcs)
      mFrontBig (val G0 rKt) 0x0c00 32 (hpcs.code hInit) hpcs.plain (hpcs.notPrecompile hInit)) ?_
  intro s1 hs1
  rcases hs1 with ⟨w', F', hs1⟩ | ⟨ctxP, sP, oP, xP, hcdP, hcodeP, hstkP, hwP, hrunP, hs1⟩
  · -- Status 0: MSTORE rKu 0, then `unlessDo (ld rKu)` takes the revert-bubble branch
    refine (hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := F') (show rKu < 2 ^ 256 by decide) [0])) ?_) s1 hs1
    refine hoare_seq (prun_sound finOut_halt (.prim (.coreOp 0x52)) (σ := (upd F' rKu (word 0), [])) rfl) ?_
    let H0 := upd F' rKu (word 0)
    have hKu0 : val H0 rKu = 0 := val_word F' rKu (by decide)
    refine hoare_seq (M := fun _ => False) ?_ (fun _ h => h.elim)
    unfold unlessDo
    refine hoare_seq (prun_sound finOut_halt _ (ev_ld (cd := ctx.calldata) (F := H0) (show rKu < 2 ^ 256 by decide) hKu0 [])) ?_
    refine hoare_weaken (P := Branch (fun _ => False) (fun _ => True))
      (fun t ht => P3WideRead.branch_st (fun hc _ _ => hc rfl) (fun _ _ _ => trivial) ht)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun _ _ h _ _ => h) (fun _ h => h.elim) (bubble_revert_hoare hnf))
  · -- Status 1: child `KeccakSlabPcs` finished with `oP`; check world preservation and return word 1
    have hxW : xP.world = w := (keccakSlabPcs_world hpcs.compiled hcodeP hstkP hrunP).trans hwP
    have hObs := keccakSlabPcsProg_refines pcsCode hpcs.compiled ctxP hcodeP sP hstkP
    rw [hrunP] at hObs
    have hPcsEval : ∃ xP', keccakSlabPcsProg.eval ctxP sP = .ok (.finished oP xP') := by
      cases he : keccakSlabPcsProg.eval ctxP sP with
      | error _ => rw [he] at hObs; exact hObs.elim
      | ok ex =>
        rw [he] at hObs
        cases ex with
        | reverted _ _ => exact hObs.elim
        | halted _ _ => exact hObs.elim
        | finished oP' xP' => exact ⟨xP', by rw [hObs.1]⟩
    obtain ⟨xP', hxEval⟩ := hPcsEval
    rw [hxW] at hs1
    let H0 := upd G0 0x0c00 (oP.take 32)
    let H := upd H0 rKu (word 1)
    have hKu1 : val H rKu = 1 := val_word H0 rKu (by decide)
    refine (hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := H0) (show rKu < 2 ^ 256 by decide) [1])) ?_) s1 hs1
    refine hoare_seq (prun_sound finOut_halt (.prim (.coreOp 0x52)) (σ := (H, [])) rfl) ?_
    -- `unlessDo (ld rKu)` takes `.skip` because `val H rKu = 1 ≠ 0`
    refine hoare_seq (M := Line w H []) ?_ ?_
    · unfold unlessDo
      refine hoare_seq (prun_sound finOut_halt _ (ev_ld (cd := ctx.calldata) (F := H) (show rKu < 2 ^ 256 by decide) hKu1 [])) ?_
      refine hoare_weaken (P := Branch (Line w H []) (fun _ => False))
        (fun t ht => P3WideRead.branch_st (fun _ _ hu => hu) (fun hc _ _ => by cases hc) ht)
        (fun _ h => h) (fun _ h => h)
        (hoare_if finOut_halt (line_stable w H []) (hoare_skip fun _ h => h) (fun _ h => h.elim))
    -- Final return-value check forces `val H 0x0c00 = 1`
    refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h) (need_pcs_ret_one hf hr)
    intro t ⟨hRet1, ht⟩
    have h0c : val H0 0x0c00 = 1 :=
      (val_off (F := H0) (a := 0x0c00) (b := rKu) (v := 1) (by decide)).symm.trans hRet1
    obtain ⟨hlenO, hword1⟩ := ret_word_one h0c
    have hKtSame : val G0 rKt = val G rKt :=
      val_off (F := G) (a := rKt) (b := 0x0c00) (v := 0) (by decide)
    have hCdSame : ctxP.calldata = rd G mFrontBig (val G rKt) := by
      rw [hcdP, hKtSame]
      exact rd_congr fun k hk _ => upd_apart G 0x0c00 (word 0) (.inr (by
        rw [word_length]; unfold mFrontBig at hk; omega))
    exact ⟨⟨ctxP, sP, oP, xP, xP', hCdSame, hcodeP, hstkP, hwP, hrunP, hxEval, hlenO, hword1, hxW⟩, H, ht⟩

/-- **`callPcs` soundness**: when `callPcs` continues under `PcsDeployed`, `slotPcs` is non-zero,
compiled `keccakSlabPcsProg` ran and returned `word 1`, and the world is unchanged. -/
theorem callPcs_sound {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {F : Nat → UInt8} {pcsCode : ByteArray} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank)
    (hnf : fns.all (fun f => noFinish f.body) = true)
    (hpcs : PcsDeployed ctx w pcsCode) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => slot ctx w slotPcs ≠ 0 ∧ PcsAccepted ctx.calldata w pcsCode ∧ ∃ H, Line w H [] s) (FinOut P)
      callPcs := by
  unfold callPcs
  simp only [seqList]
  refine hoare_seq (need_sload_pcs hf hr) fun s ⟨hInit, hs⟩ => ?_
  obtain ⟨G, hG⟩ := pcsCallData_run ctx.calldata F
  refine (hoare_seq (prun_sound finOut_halt _ hG) ?_) s hs
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h) (invokePcs_sound hf hr hnf hpcs hInit)
  rintro t ⟨⟨c, s, o, x, y, h⟩, ht⟩
  exact ⟨hInit, ⟨F, G, c, s, o, x, y, hG, h⟩, ht⟩

/-- When `slotPcs = 0`, `callPcs` immediately reverts and never continues or finishes. -/
theorem callPcs_uninit_reverts {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {F : Nat → UInt8}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank)
    (hZero : slot ctx w slotPcs = 0) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun _ => False) (FinOut (fun _ _ => False)) callPcs := by
  unfold callPcs
  simp only [seqList]
  refine hoare_seq (need_sload_pcs hf hr) fun s ⟨hNe, _⟩ => absurd hZero hNe

/-- `returnWords [pushNat 1]` finishes with `o = abi [1]` and unchanged `world`. -/
theorem returnOne_sound {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {H : Nat → UInt8} {P : Bytes → World → Prop}
    (hP : P (abi [1]) w) :
    EvmHoare fns ctx rank hidden (Line w H []) (fun _ => False) (FinOut P) (returnWords [pushNat 1]) := by
  unfold returnWords
  simp only [List.zipIdx, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, Nat.mul_zero, Nat.add_zero, seqList]
  refine hoare_seq (prun_sound finOut_halt _ (store (cd := ctx.calldata) (F := H) (by decide) (ev_push (by decide)) [])) ?_
  let H1 := upd H 0x0c00 (word 1)
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := H1) (show 32 < 2 ^ 256 by decide) [])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := H1) (show 0x0c00 < 2 ^ 256 by decide) [32])) ?_
  refine hoare_halt fun s hs => ?_
  rcases Wp.return_out (hidden := hidden) (ctx := ctx) hs with ⟨_, _, hr⟩ | ⟨t, hr, hw⟩
  · rw [hr]; trivial
  · rw [hr]
    show P (rd H1 0x0c00 32) t.world
    rw [rd_word H 0x0c00 1, hw]
    have habi1 : word 1 = abi [1] := by simp [abi]
    rwa [habi1]

/-! ## 4. Whole-Contract Jaune Acceptance Soundness of `KeccakSlabVerifierJ128` -/

private theorem reject_at (tier qe qo pow : Nat) : (keccakSlabVerifierProg tier qe qo pow).fns[fnReject]? = some fReject := by
  show (kernelFns ++ frontFns tier qe qo pow)[kernelFns.size + 0]? = _
  rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rfl

/-- The contract is the program at tier 4, with that tier's counts (`tierParams`). -/
theorem verifierJ128_eq : ∃ qe qo pow, keccakSlabVerifierJ128 = keccakSlabVerifierProg 4 qe qo pow := ⟨_, _, _, rfl⟩

theorem verifierJ128_reject_at : keccakSlabVerifierJ128.fns[fnReject]? = some fReject := by
  obtain ⟨qe, qo, pow, e⟩ := verifierJ128_eq
  rw [e]; exact reject_at 4 qe qo pow

theorem verifierJ128_reject_lt : fnReject < keccakSlabVerifierJ128.fns.size :=
  (Array.getElem?_eq_some_iff.mp verifierJ128_reject_at).1

/-- Hoare specification of `keccakSlabVerifierJ128.main` on `verifyReceipt(bytes32,bytes32,bytes)`. -/
theorem main_verifyReceipt_sound {ctx : CallContext} {w : World} {pcsCode : ByteArray}
    (hl : ctx.calldata.length < 2 ^ 128)
    (hsel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (hpcs : PcsDeployed ctx w pcsCode) (F : Nat → UInt8) :
    let Post : Bytes → World → Prop := fun o w' =>
      Bound ctx.calldata ∧ slot ctx w slotPcs ≠ 0 ∧ PcsAccepted ctx.calldata w pcsCode ∧ o = abi [1] ∧ w' = w
    EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
      (Line w F []) (fun _ => False) (FinOut Post) keccakSlabVerifierJ128.main := by
  intro Post
  have hf := verifierJ128_reject_at
  have hr := verifierJ128_reject_lt
  have rejects : ∀ (sig : String) (G : Nat → UInt8) (Q : Frame.State → Prop),
      EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
        (Line w G []) Q (FinOut Post) (revertErr sig) :=
    fun sig G Q => hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => finOut_rev o h)
      (Tactics.revertErr_halts _ _ _ _ sig)
  obtain ⟨qe, qo, pow, e⟩ := verifierJ128_eq
  rw [show keccakSlabVerifierJ128.main = (keccakSlabVerifierProg 4 qe qo pow).main by rw [e]]
  unfold keccakSlabVerifierProg selectorDispatch
  simp only [List.foldr, ifThenElse]
  refine hoare_seq (prun_sound finOut_halt _ ((ev_lt (KeccakSlab.Binding.ev_size (by omega)) (ev_push (by decide))) [])) ?_
  refine hoare_weaken (P := Branch (Line w F []) (Line w F []))
    (fun s hs => P3WideRead.branch_st (fun _ t ht => ht) (fun _ t ht => ht) hs)
    (fun _ h => h) (fun _ h => h)
    (hoare_if finOut_halt (fun _ _ h _ _ => h) (rejects _ _ _) ?_)
  simp only [seqList]
  have sv : Ev ctx.calldata F eCallSelector (selector ctx.calldata) := by
    have := ev_shr (KeccakSlab.Binding.ev_cdl (ev_push (F := F) (cd := ctx.calldata) (show 0 < 2 ^ 256 by decide))) (show 224 < 2 ^ 256 by decide)
    rw [Nat.shiftRight_eq_div_pow] at this; exact this
  have slt : selector ctx.calldata < 2 ^ 256 := by
    have := KeccakSlab.Binding.wordAt_lt ctx.calldata 0; unfold selector; omega
  refine hoare_seq (prun_sound finOut_halt _ (store (a := varAddr 0) (by decide) sv [])) ?_
  have v0 : val (upd F (varAddr 0) (word (selector ctx.calldata))) (varAddr 0) = selector ctx.calldata :=
    val_word F _ slt
  generalize upd F (varAddr 0) (word (selector ctx.calldata)) = G at v0 ⊢
  have eq1 := ev_eq (ev_ld (cd := ctx.calldata) (show varAddr 0 < 2 ^ 256 by decide) v0)
    (ev_push (F := G) (cd := ctx.calldata)
      (show (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat < 2 ^ 256 from
        Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
  rw [ite_eq_left hsel] at eq1
  refine hoare_seq (prun_sound finOut_halt _ (eq1 [])) ?_
  refine hoare_weaken (P := Branch (Line w G []) (fun _ => False))
    (fun s hs => P3WideRead.branch_st (fun _ t ht => ht) (fun h _ _ => by cases h) hs)
    (fun _ h => h) (fun _ h => h)
    (hoare_if finOut_halt (fun _ _ h _ _ => h) ?_ (fun _ h => h.elim))
  refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (parse_sound hf hr hl G)) fun s ⟨H1, hp, hs⟩ => ?_
  refine (hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (bind_sound hf hr hp)) fun s ⟨hb, H2, hs⟩ => ?_) s hs
  refine (hoare_seq frontRun_line fun s ⟨H3, hs⟩ => ?_) s hs
  refine (hoare_seq (callPcs_sound hf hr verifierJ128_fns_noFinish hpcs) fun s ⟨hInit, hPcs, H4, hs⟩ => ?_) s hs
  exact returnOne_sound ⟨hb, hInit, hPcs, rfl, rfl⟩ s hs

/-- **Jaune acceptance soundness of compiled `KeccakSlabVerifierJ128` + `KeccakSlabPcs`**:
for any Jaune `Frame.run` of the compiled `keccakSlabVerifierJ128` bytecode on `verifyReceipt`
that finishes normally with `(o, t)` under `PcsDeployed`:
1. The envelope is bound to `(vkDigest, statementsRoot)` (`Bound ctx.calldata`),
2. `slotPcs` is initialized (`slot ctx s.world slotPcs ≠ 0`),
3. The `STATICCALL` into compiled `KeccakSlabPcs` finished, satisfied `keccakSlabPcsProg.eval`,
   returned `word 1`, and preserved `s.world`, and
4. `verifyReceipt` returned `abi [1]` and preserved `s.world`. -/
theorem keccakSlabVerifierJ128_accepts_sound {code pcsCode : ByteArray}
    (hComp : keccakSlabVerifierJ128.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hEmpty : s.machine.stack = [])
    (hl : ctx.calldata.length < 2 ^ 128)
    (hsel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (hpcs : PcsDeployed ctx s.world pcsCode)
    (hRun : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Bound ctx.calldata ∧ slot ctx s.world slotPcs ≠ 0 ∧ PcsAccepted ctx.calldata s.world pcsCode ∧
      o = abi [1] ∧ t.world = s.world := by
  have hObs := keccakSlabVerifierJ128_refines code hComp ctx hCode s hEmpty
  have hMain := main_verifyReceipt_sound hl hsel hpcs (mb s.machine.memory) s ⟨rfl, rfl, by rw [hEmpty]; rfl⟩
  have hEval : FinOut (fun o' w' => Bound ctx.calldata ∧ slot ctx s.world slotPcs ≠ 0 ∧
      PcsAccepted ctx.calldata s.world pcsCode ∧ o' = abi [1] ∧ w' = s.world) (keccakSlabVerifierJ128.eval ctx s) := by
    unfold EvmProg.eval
    cases hSt : evalStmt keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size keccakSlabVerifierJ128.main 0 s with
    | halt res => rw [hSt] at hMain; exact hMain
    | cont s' => rw [hSt] at hMain; exact hMain.elim
  have hRes := finOut_obs _ _ hObs hEval
  rw [hRun] at hRes
  exact hRes

/-- **Tooth: uninitialized `KeccakSlabVerifierJ128` (`slotPcs = 0`) never accepts any `verifyReceipt`.** -/
#tooth keccakSlabVerifierJ128_uninitialized_reverts :
    ∀ {code : ByteArray} (_ : keccakSlabVerifierJ128.compile = .ok code)
      {ctx : CallContext} (_ : ctx.code = code)
      {s t : Frame.State} {o : Bytes} (_ : s.machine.stack = [])
      (_ : ctx.calldata.length < 2 ^ 128)
      (_ : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
      (_ : slot ctx s.world slotPcs = 0),
      Frame.run ⟨0, ctx, s⟩ ≠ .ok (.finished o t) := by
  intro code hComp ctx hCode s t o hEmpty hl hsel hZero hRun
  have hf := verifierJ128_reject_at
  have hr := verifierJ128_reject_lt
  have rejects : ∀ (sig : String) (G : Nat → UInt8) (Q : Frame.State → Prop),
      EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
        (Line s.world G []) Q (FinOut (fun _ _ => False)) (revertErr sig) :=
    fun sig G Q => hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => finOut_rev o h)
      (Tactics.revertErr_halts _ _ _ _ sig)
  have hMain : EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
      (Line s.world (mb s.machine.memory) []) (fun _ => False) (FinOut (fun _ _ => False))
      keccakSlabVerifierJ128.main := by
    obtain ⟨qe, qo, pow, e⟩ := verifierJ128_eq
    rw [show keccakSlabVerifierJ128.main = (keccakSlabVerifierProg 4 qe qo pow).main by rw [e]]
    unfold keccakSlabVerifierProg selectorDispatch
    simp only [List.foldr, ifThenElse]
    refine hoare_seq (prun_sound finOut_halt _ ((ev_lt (KeccakSlab.Binding.ev_size (by omega)) (ev_push (by decide))) [])) ?_
    refine hoare_weaken (P := Branch (Line s.world (mb s.machine.memory) []) (Line s.world (mb s.machine.memory) []))
      (fun u hu => P3WideRead.branch_st (fun _ v hv => hv) (fun _ v hv => hv) hu)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun _ _ h _ _ => h) (rejects _ _ _) ?_)
    simp only [seqList]
    have sv : Ev ctx.calldata (mb s.machine.memory) eCallSelector (selector ctx.calldata) := by
      have := ev_shr (KeccakSlab.Binding.ev_cdl (ev_push (F := mb s.machine.memory) (cd := ctx.calldata) (show 0 < 2 ^ 256 by decide))) (show 224 < 2 ^ 256 by decide)
      rw [Nat.shiftRight_eq_div_pow] at this; exact this
    have slt : selector ctx.calldata < 2 ^ 256 := by
      have := KeccakSlab.Binding.wordAt_lt ctx.calldata 0; unfold selector; omega
    refine hoare_seq (prun_sound finOut_halt _ (store (a := varAddr 0) (by decide) sv [])) ?_
    have v0 : val (upd (mb s.machine.memory) (varAddr 0) (word (selector ctx.calldata))) (varAddr 0) = selector ctx.calldata :=
      val_word (mb s.machine.memory) _ slt
    generalize upd (mb s.machine.memory) (varAddr 0) (word (selector ctx.calldata)) = G at v0 ⊢
    have eq1 := ev_eq (ev_ld (cd := ctx.calldata) (show varAddr 0 < 2 ^ 256 by decide) v0)
      (ev_push (F := G) (cd := ctx.calldata)
        (show (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat < 2 ^ 256 from
          Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
    rw [ite_eq_left hsel] at eq1
    refine hoare_seq (prun_sound finOut_halt _ (eq1 [])) ?_
    refine hoare_weaken (P := Branch (Line s.world G []) (fun _ => False))
      (fun u hu => P3WideRead.branch_st (fun _ v hv => hv) (fun h _ _ => by cases h) hu)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun _ _ h _ _ => h) ?_ (fun _ h => h.elim))
    refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
        (parse_sound hf hr hl G)) fun u ⟨H1, hp, hu⟩ => ?_
    refine (hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
        (bind_sound hf hr hp)) fun u ⟨_, H2, hu⟩ => ?_) u hu
    refine (hoare_seq frontRun_line fun u ⟨H3, hu⟩ => ?_) u hu
    refine (hoare_seq (callPcs_uninit_reverts hf hr hZero) fun _ h => h.elim) u hu
  have hObs := keccakSlabVerifierJ128_refines code hComp ctx hCode s hEmpty
  have hM := hMain s ⟨rfl, rfl, by rw [hEmpty]; rfl⟩
  have hEval : FinOut (fun _ _ => False) (keccakSlabVerifierJ128.eval ctx s) := by
    unfold EvmProg.eval
    cases hSt : evalStmt keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size keccakSlabVerifierJ128.main 0 s with
    | halt res => rw [hSt] at hM; exact hM
    | cont s' => rw [hSt] at hM; exact hM.elim
  have hRes := finOut_obs _ _ hObs hEval
  rw [hRun] at hRes
  exact hRes

/-! ## 5. Tier-4 (`EvmJohnson128`) `WPRG` Constraint Evaluation Soundness -/

/-- **Compiled `WPRG` constraint evaluation at `EvmJohnson128` (tier 4)**:
`KeccakSlab.Run.weights_evaluated` and `KeccakSlab.Run.const_evaluated` of the functions of `keccakSlabVerifierJ128`: `_wprg_weights`,
`_weight_fold` and `_outer_const` evaluate the key's `WordSys.weight` (whose multilinear extension is `Dsig.Verifier.WordRowsSpec.weight_mle`)
and `WordSys.constSum`. -/
theorem keccakSlabVerifierJ128_constraints_sound {ctx : CallContext} {w : World} {C : Prop}
    {K : KeccakSlab.Run.Sections} (hl : ctx.calldata.length < 2 ^ 256)
    {L : KeccakSlab.Run.Lay} {P : KeccakSlab.Run.Challenges} {m rank : Nat}
    (hrF : fnFold < rank) (hrC : fnConst < rank) (hK : K.Ok)
    {μW μC : KeccakSlab.Run.Mem} {eB lB a : Nat} {t0 : Dreggference.Evm.P3GateField.F}
    (hEval : KeccakSlab.Run.EvalArgs L K P m μW)
    (hConst : KeccakSlab.Run.ConstArgs eB lB K.n a K.k K.N K.consts P.γ P.γ2 P.scale t0 P.r P.rI μC) :
    KeccakSlab.Run.Does keccakSlabVerifierJ128.fns ctx w C rank μW
      (.seq (.callFn fnWeights) (.callFn fnFold)) (fun ν =>
        KeccakSlab.Run.KeyOk ctx.calldata K.offs K.terms K.N K.M K.W ∧
        ν 684 = KeccakSlab.Mul.rep (Dsig.Piop.CommRingOps.mul P.scale
          ((KeccakSlab.Run.keySys ctx.calldata K).weight
            [Dsig.Piop.CommRingOps.one, P.γ, P.γ2]
            (KeccakSlab.Run.outerPt K P) (KeccakSlab.Run.innerPt K P m)))) ∧
    KeccakSlab.Run.Does keccakSlabVerifierJ128.fns ctx w C rank μC
      (.callFn fnConst) (fun ν =>
        (∀ x, x < 2 ^ (K.n - a) → ν (eB + x) = KeccakSlab.Mul.rep (KeccakSlab.Run.eqN (fun j => P.rI (a + j)) (K.n - a) x)) ∧
        (∀ x, x < 2 ^ a → ν (lB + x) = KeccakSlab.Mul.rep (KeccakSlab.Run.eqN P.rI a x)) ∧
        (KeccakSlab.Run.KeyOk ctx.calldata K.offs K.terms K.N K.M K.W →
          ν 177 = KeccakSlab.Mul.rep (Dsig.Piop.CommRingOps.add t0
            (Dsig.Piop.CommRingOps.mul P.scale
              ((KeccakSlab.Run.keySys ctx.calldata K).constSum
                [Dsig.Piop.CommRingOps.one, P.γ, P.γ2] (KeccakSlab.Run.outerPt K P))))) ∧
        KeccakSlab.Run.Same (KeccakSlab.Run.constD eB lB (K.n - a) a) μC ν) :=
by
  obtain ⟨qe, qo, pow, e⟩ := verifierJ128_eq
  rw [e]
  exact ⟨KeccakSlab.Run.weights_evaluated hl hrF hEval, KeccakSlab.Run.const_evaluated hl hrC hK hConst⟩

/-! ## 6. Bridge to `WhirOrderGate` and `V_solana_records_wprg` -/

/-- `p.verifier` runs compiled `keccakSlabVerifierJ128` and its `slotPcs` (whenever initialized)
runs compiled `keccakSlabPcsProg`, on a chain without state gas. -/
structure SlabDeployed (p : Params) (ctx : CallContext) (w : World) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  slab : ∃ code, keccakSlabVerifierJ128.compile = .ok code ∧ RunsCode ctx w p.verifier code
  pcs : ∃ pcsCode, keccakSlabPcsProg.compile = .ok pcsCode ∧
    ∀ ctxV : CallContext, ctxV.recipient = (Nat.toU256 p.verifier).toAddress →
      ctxV.block = ctx.block → PcsDeployed ctxV w pcsCode

/-- The key, the public block or the statement's root of this envelope is another one than `key`'s or `block`'s, with the same Keccak-256 hash. -/
def Collision (env key block : Bytes) : Prop :=
  (envKey env ≠ key ∧ keccakNat (envKey env) = keccakNat key) ∨
  (envBlock env ≠ block ∧ keccakNat (envBlock env) = keccakNat block) ∨
  ([1, 0] ++ word (keccakNat (envBlock env)) ≠ [1, 0] ++ word (keccakNat block) ∧
    rootOf (envBlock env) = rootOf block)

/-- **From `WhirOrderGate.AcceptedBy` to `Carries` + `PcsAccepted`**:
when `WhirOrderGate` is deployed over compiled `KeccakSlabVerifierJ128` + `KeccakSlabPcs`,
an envelope that it accepted carries `p.vk` and `WhirOrderGate.statementsRoot p seq root anchor`, and
executed compiled `keccakSlabPcsProg` returning `word 1`. -/
theorem accepted_j128_sound {p : Params} {ctx : CallContext} {w : World} {seq root anchor : Nat} {env : Bytes}
    (hd : SlabDeployed p ctx w) (hAcc : WhirOrderGate.AcceptedBy p ctx w seq root anchor env) :
    ∃ pcsCode : ByteArray,
      keccakSlabPcsProg.compile = .ok pcsCode ∧
      Carries env p.vk (WhirOrderGate.statementsRoot p seq root anchor) ∧
      PcsAccepted (callInput Erc8551.Sel.verifyReceipt [p.vk, WhirOrderGate.statementsRoot p seq root anchor, 96, env.length] env) w pcsCode := by
  obtain ⟨code, hComp, hc, hdel, hpre⟩ := hd.slab
  obtain ⟨pcsCode, hPcsComp, hPcsDep⟩ := hd.pcs
  obtain ⟨hseq, hroot, hanc, hsmall, w', hran⟩ := hAcc
  have hvk : p.vk < 2 ^ 256 := p.small.2.1
  have hsr : WhirOrderGate.statementsRoot p seq root anchor < 2 ^ 256 := keccak_lt _
  obtain ⟨i0, i1, i2, i3, i4⟩ := input_words hvk hsr env (by omega)
  have hlen : (callInput Erc8551.Sel.verifyReceipt [p.vk, WhirOrderGate.statementsRoot p seq root anchor, 96, env.length] env).length < 2 ^ 65 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -, -, -, h9, h10, -⟩ :=
    hran.child hd.stateGas (by omega) (by decide) (by rw [hc]; exact hdel) hpre
  have hpcsC : PcsDeployed ctxC sC.world pcsCode := by
    rw [h4]; exact hPcsDep ctxC h9 h10
  obtain ⟨b, -, hPcsAcc, -, -⟩ := keccakSlabVerifierJ128_accepts_sound hComp (h2.trans hc) h3
    (by rw [h1]; omega) (by rw [h1]; exact i0.trans (by decide +kernel)) hpcsC h5
  rw [h4, h1] at hPcsAcc
  rw [h1] at b
  generalize callInput Erc8551.Sel.verifyReceipt [p.vk, WhirOrderGate.statementsRoot p seq root anchor, 96, env.length] env = cd at *
  have k0 : keyLength cd = wordAt' env 0 / 2 ^ 224 := by
    unfold keyLength wordAt'; rw [← i4 0 32]
  have k1 : envKey env = range env 4 (keyLength cd) := by rw [envKey, k0]
  have k2 : envBlock env = range env (4 + keyLength cd + 44) (blockLength cd) := by
    have e : wordAt' cd (136 + keyLength cd + 10) = wordAt' env (4 + keyLength cd + 10) := by
      unfold wordAt'; rw [← i4 (4 + keyLength cd + 10) 32, show 132 + (4 + keyLength cd + 10) = 136 + keyLength cd + 10 by omega]
    unfold blockLength envBlock
    simp only [e, ← k0]
  have key := b.key
  have rt := b.root
  have ft := b.fits
  rw [show range cd 136 (keyLength cd) = range env 4 (keyLength cd) from i4 4 _, i1, ← k1] at key
  rw [show range cd (136 + keyLength cd + 44) (blockLength cd) = range env (4 + keyLength cd + 44) (blockLength cd) by
    rw [← i4, show 132 + (4 + keyLength cd + 44) = 136 + keyLength cd + 44 by omega], i2, ← k2] at rt
  rw [i3] at ft
  exact ⟨pcsCode, hPcsComp,
    ⟨key, rt, by rw [k1, k2, KeccakSlab.Binding.range_length, KeccakSlab.Binding.range_length]; exact ft⟩,
    hPcsAcc⟩

/-- **From `WhirOrderGate.AcceptedBy` to the circuit's statement**: under `SlabDeployed` pinned to
the immutable `vkDigest cfg`, an accepted envelope either holds a Keccak-256 collision with the
circuit's key or public block, or carries exactly those, and then a trace of the circuit on them
(`Backed`) gives `RecordsStatementOk cfg p.program p.genesis seq root anchor`. -/
theorem accepted_j128_records_ok {cfg : RecordsConfig} {p : Params} {ctx : CallContext}
    {w : World} {seq root anchor : Nat} {env : Bytes}
    (hd : SlabDeployed p ctx w)
    (hvk : p.vk = vkDigest cfg) (hprog : cfg.program = p.program) (hgen : cfg.genesis = p.genesis)
    (hAcc : WhirOrderGate.AcceptedBy p ctx w seq root anchor env) :
    seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ anchor < 2 ^ 256 ∧
    ∃ pcsCode : ByteArray,
      keccakSlabPcsProg.compile = .ok pcsCode ∧
      Carries env (vkDigest cfg) (recordsStatementsRoot cfg seq root anchor) ∧
      PcsAccepted (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg seq root anchor, 96, env.length] env) w pcsCode ∧
      (Collision env (recordsVkPayload cfg) (blockBytes (recordsPublicPairs cfg seq root anchor 1#64)) ∨
        (envKey env = recordsVkPayload cfg ∧
         envBlock env = blockBytes (recordsPublicPairs cfg seq root anchor 1#64) ∧
         (Backed (solanaRecordsCircuit cfg) (recordsPublicPairs cfg seq root anchor 1#64) →
           RecordsStatementOk cfg p.program p.genesis seq root anchor))) := by
  have hseq := hAcc.1
  have hroot := hAcc.2.1
  have hanc := hAcc.2.2.1
  obtain ⟨pcsCode, hPcsComp, hCarries, hPcsAcc⟩ := accepted_j128_sound hd hAcc
  rw [hvk, ← recordsStatementsRoot_eq_gate hprog hgen] at hCarries hPcsAcc
  refine ⟨hseq, hroot, hanc, pcsCode, hPcsComp, hCarries, hPcsAcc, ?_⟩
  rcases carries_key (key := recordsVkPayload cfg) hCarries with hKeyEq | hKeyCol
  · rcases carries_block (block := blockBytes (recordsPublicPairs cfg seq root anchor 1#64)) hCarries with hBlkEq | hBlkCol | hRtCol
    · right
      refine ⟨hKeyEq, hBlkEq, fun hBacked => ?_⟩
      obtain ⟨wt, hSat⟩ := hBacked
      rw [recordsPublicPairs_values] at hSat
      have hSat' : (solanaRecordsCircuit cfg).Sat
          (Erc8551.Verifier.digestWords (SolanaRecordsWprg.configStatement cfg seq root anchor) ++
           Erc8551.Verifier.digestWords p.program ++ Erc8551.Verifier.digestWords p.genesis ++
           [BitVec.ofNat 64 seq] ++ Erc8551.Verifier.digestWords root ++
           Erc8551.Verifier.digestWords anchor ++ [1#64]) wt := by
        simpa [recordsPublicWords, hprog, hgen] using hSat
      exact solanaRecordsCircuit_sound p.small.2.2.1 p.small.2.2.2.1 hseq hroot hanc hSat'
    · exact .inl (.inr (.inl hBlkCol))
    · exact .inl (.inr (.inr hRtCol))
  · exact .inl (.inl hKeyCol)

/-! ## 7. The gate over this verifier -/

/-- **What the envelope `env`, accepted in the world `w` for `(seq, root, anchor)`, showed**. -/
def Shown (cfg : RecordsConfig) (p : Params) (w : World) (env : Bytes) (seq root anchor : Nat) : Prop :=
  seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ anchor < 2 ^ 256 ∧
  ∃ pcsCode : ByteArray,
    keccakSlabPcsProg.compile = .ok pcsCode ∧
    Carries env (vkDigest cfg) (recordsStatementsRoot cfg seq root anchor) ∧
    PcsAccepted (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg seq root anchor, 96, env.length] env) w pcsCode ∧
    (Collision env (recordsVkPayload cfg) (blockBytes (recordsPublicPairs cfg seq root anchor 1#64)) ∨
      (envKey env = recordsVkPayload cfg ∧
       envBlock env = blockBytes (recordsPublicPairs cfg seq root anchor 1#64) ∧
       (Backed (solanaRecordsCircuit cfg) (recordsPublicPairs cfg seq root anchor 1#64) →
         RecordsStatementOk cfg p.program p.genesis seq root anchor)))

/-- The gate's immutable key, program and genesis are those of the circuit. -/
structure Pinned (cfg : RecordsConfig) (p : Params) : Prop where
  key : p.vk = vkDigest cfg
  program : cfg.program = p.program
  genesis : cfg.genesis = p.genesis

/-- A call of the gate, with the world that it ran in. -/
abbrev Sent := CallContext × World

/-- An anchor digest `anchor` was authorized on-chain in `log` by `p.anchorAuthority` via `setAnchor`. -/
def AnchorRegistered (p : Params) (log : List Sent) (anchor : Nat) : Prop :=
  anchor ≠ 0 ∧
  ∃ y ∈ log,
    WhirOrderGate.selOf y.1 = WhirOrderGate.Sel.setAnchor ∧
    y.1.caller.toU256.toNat = p.anchorAuthority ∧
    OrderEscrow.at_ y.1 4 = anchor

/-- What the proof in this call of `admitBatch` showed of `(seq, root, anchor)` in its call data. -/
def ShownBy (cfg : RecordsConfig) (p : Params) (x : Sent) : Prop :=
  WhirOrderGate.AcceptedBy p x.1 x.2 (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) (WhirOrderGate.proofOf x.1) ∧
  Shown cfg p x.2 (WhirOrderGate.proofOf x.1) (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68)

/-- `root` is the root in one of these calls, whose proof showed it under an on-chain registered anchor. -/
def ShownIn (cfg : RecordsConfig) (p : Params) (log : List Sent) (root : Nat) : Prop :=
  ∃ x ∈ log, OrderEscrow.at_ x.1 4 = root ∧ AnchorRegistered p log (OrderEscrow.at_ x.1 68) ∧ ShownBy cfg p x

theorem shown_of_accepted {cfg : RecordsConfig} {p : Params} {ctx : CallContext} {w : World}
    {seq root anchor : Nat} {env : Bytes}
    (hd : SlabDeployed p ctx w) (pin : Pinned cfg p)
    (hAcc : WhirOrderGate.AcceptedBy p ctx w seq root anchor env) : Shown cfg p w env seq root anchor :=
  accepted_j128_records_ok hd pin.key pin.program pin.genesis hAcc

/-- **A finished call of the gate's bytes has one of the gate's outcomes, and the proof of a root that it admitted showed it.** -/
theorem whirOrderGate_j128_outcome {cfg : RecordsConfig} {p : Params} {ctx : CallContext}
    {s t : Frame.State} {o : Bytes}
    (r : OrderEscrow.Runs (WhirOrderGate.gate p) ctx s)
    (hd : SlabDeployed p ctx s.world) (pin : Pinned cfg p)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    ∃ l, o = abi l ∧ WhirOrderGate.Outcome p ctx s.world l t.world ∧
      (WhirOrderGate.selOf ctx = WhirOrderGate.Sel.admitBatch → ShownBy cfg p (ctx, s.world)) := by
  obtain ⟨l, ho, out⟩ := WhirOrderGate.whirOrderGate_outcome r h
  refine ⟨l, ho, out, fun hsel => ?_⟩
  generalize t.world = after at out
  cases out with
  | admitted _ _ _ _ _ _ _ _ _ _ sent => exact ⟨sent, shown_of_accepted hd pin sent⟩
  | opened _ _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | anchorSet _ sel => exact absurd (hsel.symm.trans sel) (by decide)
  | said sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidRoot sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidAnchor sel => exact absurd (hsel.symm.trans sel) (by decide)
  | saidSeq sel => exact absurd (hsel.symm.trans sel) (by decide)

/-- The worlds after `w` (`WhirOrderGate.Reached`) with the calls of the gate on the way, the last one first, when the verifier and its
commitment's contract are there at each call. -/
inductive ReachedOver (p : Params) (c : CallContext) (w : World) : List Sent → World → Prop where
  | start : ReachedOver p c w [] w
  | call {log : List Sent} {w1 w2 : World} {l : List Nat} (ctx : CallContext) (h : ReachedOver p c w log w1) (here : ctx.recipient = c.recipient)
      (there : SlabDeployed p ctx w1) (o : WhirOrderGate.Outcome p ctx w1 l w2) : ReachedOver p c w ((ctx, w1) :: log) w2
  | other {log : List Sent} {w1 w2 : World} (h : ReachedOver p c w log w1) (same : ∀ k, slot c w2 k = slot c w1 k) : ReachedOver p c w log w2

theorem grounded_mono {A B : Nat → Prop} {c : CallContext} {w : World} (h : ∀ k, A k → B k) (g : Grounded A c w) : Grounded B c w :=
  ⟨fun k hk r => h k (g.roots k hk r), g.leaves⟩

theorem anchorsIn_mono {A B : Nat → Prop} {c : CallContext} {w : World} (h : ∀ k, A k → B k) (g : AnchorsIn A c w) : AnchorsIn B c w :=
  fun k hk r => h k (g k hk r)

theorem anchorRegistered_cons {p : Params} {x : Sent} {log : List Sent} {a : Nat}
    (h : AnchorRegistered p log a) : AnchorRegistered p (x :: log) a :=
  ⟨h.1, let ⟨y, hy, r⟩ := h.2; ⟨y, List.mem_cons_of_mem _ hy, r⟩⟩

/-- **Every marked anchor in storage was authorized on-chain by `p.anchorAuthority` via `setAnchor`.** -/
theorem whirOrderGate_j128_anchors_reached {p : Params}
    {c : CallContext} {w w' : World} {log : List Sent}
    (hNew : ∀ k, slot c w k = 0) (h : ReachedOver p c w log w') :
    AnchorsIn (AnchorRegistered p log) c w' := by
  induction h with
  | start => exact WhirOrderGate.anchorsIn_new hNew
  | @call log w1 _ _ ctx _ here _ o ih =>
    have old : AnchorsIn (AnchorRegistered p ((ctx, w1) :: log)) c w1 :=
      anchorsIn_mono (fun _ ha => anchorRegistered_cons ha) ih
    exact (WhirOrderGate.anchorsIn_step o (old.congr here.symm) fun sel auth nz =>
      ⟨nz, (ctx, w1), List.mem_cons_self, sel, auth, rfl⟩).congr here
  | other _ same ih => exact ih.of_slots same

/-- **Every root that a gate marked was shown by a call that it was sent under an anchor registered by
`p.anchorAuthority`, and every leaf is under such a root**, from a gate with no marks. -/
theorem whirOrderGate_j128_grounded_reached {cfg : RecordsConfig} {p : Params}
    {c : CallContext} {w w' : World} {log : List Sent} (pin : Pinned cfg p)
    (hNew : ∀ k, slot c w k = 0) (h : ReachedOver p c w log w') :
    Grounded (ShownIn cfg p log) c w' := by
  induction h with
  | start => exact WhirOrderGate.grounded_new hNew
  | @call log w1 _ _ ctx hprev here there o ih =>
    have hanc := (whirOrderGate_j128_anchors_reached hNew hprev).congr here.symm
    have old : Grounded (ShownIn cfg p ((ctx, w1) :: log)) c w1 :=
      grounded_mono (fun _ ⟨x, m, r, ar, sb⟩ => ⟨x, List.mem_cons_of_mem _ m, r, anchorRegistered_cons ar, sb⟩) ih
    exact (WhirOrderGate.grounded_step o (old.congr here.symm) fun anc a =>
      ⟨(ctx, w1), List.mem_cons_self, rfl, anchorRegistered_cons (hanc _ (WhirOrderGate.at_lt 68) anc),
        a, shown_of_accepted there pin a⟩).congr here
  | other _ same ih => exact ih.of_slots same

/-- **A settled order's record is under a root that a call of the gate showed under an on-chain
registered anchor**. -/
theorem whirOrderGate_j128_settled_grounded {cfg : RecordsConfig} {p : Params}
    {pe : OrderEscrow.Params} {ctx cG : CallContext} {w0 w w' : World} {log : List Sent} (pin : Pinned cfg p)
    (hNew : ∀ k, slot cG w0 k = 0)
    (hReach : ReachedOver p cG w0 log w)
    (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1)
    (d : Deployed p ctx w pe.gate)
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress) :
    ∃ x ∈ log, AnchorRegistered p log (OrderEscrow.at_ x.1 68) ∧ ShownBy cfg p x ∧ ∃ index sibs,
      List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = OrderEscrow.at_ x.1 4 := by
  obtain ⟨root, index, sibs, ⟨x, hx, hroot, hreg, shown⟩, hlen, hidx, hpath⟩ :=
    WhirOrderGate.settled_grounded o was d hG (whirOrderGate_j128_grounded_reached pin hNew hReach)
  exact ⟨x, hx, hreg, shown, index, sibs, hlen, hidx, hpath.trans hroot.symm⟩

/-- The circuit holds on `(seq, root, anchor)` of this call. -/
def BackedBy (cfg : RecordsConfig) (x : Sent) : Prop :=
  Backed (solanaRecordsCircuit cfg)
    (recordsPublicPairs cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)

/-- **Both contracts took the proof in this call, for the circuit's own immutable key and public words**. -/
structure Opened (cfg : RecordsConfig) (p : Params) (x : Sent) : Prop where
  accepted : WhirOrderGate.AcceptedBy p x.1 x.2 (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) (WhirOrderGate.proofOf x.1)
  opening : ∃ pcsCode : ByteArray, keccakSlabPcsProg.compile = .ok pcsCode ∧
    PcsAccepted (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68), 96,
      (WhirOrderGate.proofOf x.1).length] (WhirOrderGate.proofOf x.1)) x.2 pcsCode
  key : envKey (WhirOrderGate.proofOf x.1) = recordsVkPayload cfg
  block : envBlock (WhirOrderGate.proofOf x.1) = blockBytes (recordsPublicPairs cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)

/-- A proof that was taken with nothing behind it: no trace of the circuit has these public words. -/
def FalseProof (cfg : RecordsConfig) (p : Params) (x : Sent) : Prop := Opened cfg p x ∧ ¬ BackedBy cfg x

/-- The proof system is sound on these calls. -/
def ExtractsOn (cfg : RecordsConfig) (p : Params) (log : List Sent) : Prop := ∀ x ∈ log, Opened cfg p x → BackedBy cfg x

/-- A showing with no collision in its envelope is an opening of the circuit's own statement. -/
theorem ShownBy.opened {cfg : RecordsConfig} {p : Params} {x : Sent} (h : ShownBy cfg p x) :
    Collision (WhirOrderGate.proofOf x.1) (recordsVkPayload cfg)
      (blockBytes (recordsPublicPairs cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)) ∨
      Opened cfg p x := by
  obtain ⟨acc, _, _, _, code, comp, _, pcs, col | ⟨key, block, _⟩⟩ := h
  · exact .inl col
  · exact .inr ⟨acc, ⟨code, comp, pcs⟩, key, block⟩

/-- **A settled order's record is under an unboundedly anchored batch, or one of the calls shows why not.**
When every anchor registered on-chain by `p.anchorAuthority` corresponds to an authentic batch in
`batches` (of ANY unbounded length `seq = 1, 2, ...`), a settled order's record climbs to a batch
in `batches`, or its envelope holds a Keccak-256 collision, or a bank hash collides with an
authorized BLAKE3 anchor digest, or its proof is a `FalseProof`. -/
theorem whirOrderGate_j128_settled_anchored_or_false {cfg : RecordsConfig} {p : Params}
    {batches : List AnchoredBatch}
    {pe : OrderEscrow.Params} {ctx cG : CallContext} {w0 w w' : World} {log : List Sent} (pin : Pinned cfg p)
    (hAnc : AnchorsBackedBy cfg (AnchorRegistered p log) batches)
    (hNew : ∀ k, slot cG w0 k = 0)
    (hReach : ReachedOver p cG w0 log w)
    (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1)
    (d : Deployed p ctx w pe.gate)
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress) :
    ∃ x ∈ log, let seq := OrderEscrow.at_ x.1 36; let root := OrderEscrow.at_ x.1 4; let anc := OrderEscrow.at_ x.1 68
      AnchorRegistered p log anc ∧
      (∃ index sibs, List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = root) ∧
      ((∃ b ∈ batches, b.seq = seq ∧ b.root = root) ∨
       Collision (WhirOrderGate.proofOf x.1) (recordsVkPayload cfg) (blockBytes (recordsPublicPairs cfg seq root anc 1#64)) ∨
       (∃ bankHash, bankHash < 2 ^ 256 ∧ SecondOpening cfg batches seq root bankHash) ∨
       FalseProof cfg p x) := by
  obtain ⟨x, hx, hreg, shown, path⟩ := whirOrderGate_j128_settled_grounded pin hNew hReach o was d hG
  refine ⟨x, hx, hreg, path, ?_⟩
  rcases shown.opened with col | opened
  · exact .inr (.inl col)
  by_cases backed : BackedBy cfg x
  · obtain ⟨_, hseq, hroot, hancLt, _, _, _, _, col | ⟨_, _, ok⟩⟩ := shown
    · exact .inr (.inl col)
    · obtain ⟨bh, hlt, -, heq⟩ := (ok backed).anchored
      rcases records_member_or_second_opening hAnc hseq hroot hlt hreg heq with mem | second
      · exact .inl mem
      · exact .inr (.inr (.inl ⟨bh, hlt, second⟩))
  · exact .inr (.inr (.inr ⟨opened, backed⟩))

/-- **A settled order's record is under an unboundedly anchored batch**, when the proof system is sound
on the calls that were sent (`ExtractsOn`), or a hash is broken in one of them. -/
theorem whirOrderGate_j128_settled_anchored {cfg : RecordsConfig} {p : Params}
    {batches : List AnchoredBatch}
    {pe : OrderEscrow.Params} {ctx cG : CallContext} {w0 w w' : World} {log : List Sent} (pin : Pinned cfg p)
    (hAnc : AnchorsBackedBy cfg (AnchorRegistered p log) batches)
    (hNew : ∀ k, slot cG w0 k = 0)
    (hReach : ReachedOver p cG w0 log w)
    (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1)
    (d : Deployed p ctx w pe.gate)
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress)
    (hSound : ExtractsOn cfg p log) :
    ∃ x ∈ log, let seq := OrderEscrow.at_ x.1 36; let root := OrderEscrow.at_ x.1 4; let anc := OrderEscrow.at_ x.1 68
      AnchorRegistered p log anc ∧
      (∃ index sibs, List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = root) ∧
      ((∃ b ∈ batches, b.seq = seq ∧ b.root = root) ∨
       Collision (WhirOrderGate.proofOf x.1) (recordsVkPayload cfg) (blockBytes (recordsPublicPairs cfg seq root anc 1#64)) ∨
       ∃ bankHash, bankHash < 2 ^ 256 ∧ SecondOpening cfg batches seq root bankHash) := by
  obtain ⟨x, hx, hreg, path, anchored | col | second | ⟨opened, no⟩⟩ :=
    whirOrderGate_j128_settled_anchored_or_false pin hAnc hNew hReach o was d hG
  · exact ⟨x, hx, hreg, path, .inl anchored⟩
  · exact ⟨x, hx, hreg, path, .inr (.inl col)⟩
  · exact ⟨x, hx, hreg, path, .inr (.inr second)⟩
  · exact absurd (hSound x hx opened) no

/-- A yes of the trace check is a trace (`BackedBy`). -/
theorem backed_of_traceCheck {cfg : RecordsConfig} {seq root anchor bankHash : Nat}
    (h : traceCheck cfg (recordsWitnessInputs cfg seq root anchor bankHash) 1#64 = true) :
    Backed (solanaRecordsCircuit cfg) (recordsPublicPairs cfg seq root anchor 1#64) := by
  unfold Backed
  rw [recordsPublicPairs_values]
  exact sat_of_traceCheck h

#assert_std_axioms
  noFinish_sound frontRun_stack keccakSlabPcs_world frontRun_line
  pcsCallData_run ret_word_one callPcs_sound callPcs_uninit_reverts returnOne_sound
  keccakSlabVerifierJ128_accepts_sound keccakSlabVerifierJ128_uninitialized_reverts
  keccakSlabVerifierJ128_constraints_sound
  accepted_j128_sound accepted_j128_records_ok shown_of_accepted
  whirOrderGate_j128_outcome whirOrderGate_j128_anchors_reached
  whirOrderGate_j128_grounded_reached whirOrderGate_j128_settled_grounded
  ShownBy.opened whirOrderGate_j128_settled_anchored_or_false whirOrderGate_j128_settled_anchored backed_of_traceCheck


/-! ## The two-transaction deployment

A staged opening names the exact bytes of a PCS invocation. Only a successful run of the
front can write a marker. The history below starts with no markers and allows other calls
that leave the verifier's storage alone. No assumption about all Keccak inputs is needed.
A different preimage for a marker is exhibited as a collision on the two actual calls. -/

namespace Crank
open Dreggference.Evm.KeccakSlab.Binding (ev_cdl ev_size ev_gt ev_hash wordAt_lt bit_ne range_length val_far)
open Dreggference.Evm.WhirOrderGate (slot_congr)
open Dreggference.Evm.OrderEscrow (at_)

def marker (vk root : Nat) (packet : Bytes) : Nat := keccakNat (abi [vk, root] ++ packet)

def packetOf (cd : Bytes) : Bytes := range cd 132 (wordAt' cd 100)

def tagged (cd : Bytes) : Prop := wordAt' cd 132 / 2 ^ 224 = (abiSelector32 openingSig).toNat

/-- The packet was assembled from the memory of the actual completed front, including
the sumchecks. The prefix is run as one statement so that all its intermediate states agree. -/
def Prepared (ctx : CallContext) (w : World) (packet : Bytes) : Prop :=
  Bound ctx.calldata ∧ ∃ (s t : Frame.State) (G : Nat → UInt8),
    s.world = w ∧ s.machine.stack = [] ∧
    evalStmt stagedJ128.fns ctx stagedJ128.fns.size
      (seqList [parseEnvelope, bindEnvelope, frontRun]) 0 s = .cont t ∧
    prun ctx.calldata pcsCallData (mb t.machine.memory, []) = some (G, []) ∧
    packet = rd G mFrontBig (val G rKt)

def key (cd packet : Bytes) := marker (wordAt' cd 4) (wordAt' cd 36) packet

/-- Either the front installed one marker, or storage is unchanged. A staged
verification additionally requires a marker and a positive answer from the PCS bytes. -/
def Result (ctx : CallContext) (w : World) (pcsCode : ByteArray) (o : Bytes) (w' : World) : Prop :=
  (selector ctx.calldata = (abiSelector32 stageSig).toNat ∧
    ∃ packet, Prepared ctx w packet ∧ key ctx.calldata packet ≠ 0 ∧
      w' = Wp.write ctx w (key ctx.calldata packet) 1) ∨
  (w' = w ∧ (selector ctx.calldata = Erc8551.Sel.verifyReceipt →
    o = abi [1] ∧
    (tagged ctx.calldata → key ctx.calldata (packetOf ctx.calldata) ≠ 0 ∧
      slot ctx w (key ctx.calldata (packetOf ctx.calldata)) ≠ 0 ∧
      PacketAccepted (packetOf ctx.calldata) w pcsCode) ∧
    (¬ tagged ctx.calldata → Bound ctx.calldata ∧ PcsAccepted ctx.calldata w pcsCode)))

variable {ctx : CallContext} {w : World} {F : Nat → UInt8} {pc : ByteArray}
  {P : Bytes → World → Prop}

abbrev Checks (ctx : CallContext) (w : World) (F : Nat → UInt8)
    (Q : Frame.State → Prop) (P : Bytes → World → Prop) (body : EvmStmt) :=
  EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
    (Line w F []) Q (FinOut P) body

theorem check {e : EvmStmt} {v : Nat} (h : Ev ctx.calldata F e v) :
    Checks ctx w F (fun t => v ≠ 0 ∧ Line w F [] t) P (needF e errProofFormat) :=
  hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
    (need_sound verifierJ128_reject_at verifierJ128_reject_lt h (by decide))

theorem bindPacket_sound :
    Checks ctx w F (fun t => ∃ G, Line w G [] t ∧
      rd G mFrontBig (val G rKt) = rd F mFrontBig (val F rKt) ∧
      Ev ctx.calldata G stageKey (key ctx.calldata (rd F mFrontBig (val F rKt))) ∧
      key ctx.calldata (rd F mFrontBig (val F rKt)) ≠ 0) P bindPacket := by
  unfold bindPacket
  simp only [seqList]
  refine hoare_seq (check (ev_lt (ev_ld (by decide) rfl) (ev_push (by decide)))) fun s ⟨hn, hs⟩ => ?_
  have hn := bit_ne.mp hn
  refine (hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_) s hs
  refine hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_
  let b := mFrontBig - 64
  let l := [wordAt' ctx.calldata 4, wordAt' ctx.calldata 36]
  let G := Wp.put F b l
  have len : val G rKt = val F rKt := Wp.val_put F l (by decide)
  have data : rd G mFrontBig (val G rKt) = rd F mFrontBig (val F rKt) := by
    rw [len]
    exact rd_congr fun k hk _ => Wp.put_apart l F b (.inr hk)
  have bytes : rd G b (64 + val F rKt) = abi l ++ rd F mFrontBig (val F rKt) := by
    rw [rd_split]
    have head : rd G b 64 = abi l := Wp.rd_put l F b
    rw [head, show b + 64 = mFrontBig from rfl]
    rw [len] at data
    rw [data]
  have hk : Ev ctx.calldata G stageKey (key ctx.calldata (rd F mFrontBig (val F rKt))) := by
    have h := ev_hash (cd := ctx.calldata) (ev_push (show b < 2 ^ 256 by decide))
      (ev_add (ev_push (show 64 < 2 ^ 256 by decide)) (ev_ld (by decide) len) (by omega))
    rw [bytes] at h
    exact h
  exact hoare_weaken (fun _ h => h) (fun _ ⟨nz, h⟩ => ⟨G, h, data, hk, nz⟩) (fun _ h => h) (check hk)

theorem loadPacket_sound (hl : ctx.calldata.length < 2 ^ 128) :
    Checks ctx w F (fun t => ∃ G, Line w G [] t ∧
      rd G mFrontBig (val G rKt) = packetOf ctx.calldata) P loadPacket := by
  unfold loadPacket
  simp only [seqList]
  refine hoare_seq (M := Line w F []) ?_ ?_
  · unfold needF unlessDo
    refine hoare_seq (hoare_seq (line_callvalue_eq finOut_halt [])
      (prun_sound (σ := (F, [if ctx.value.toNat = 0 then 1 else 0])) finOut_halt _ rfl)) ?_
    refine hoare_weaken (P := Branch (Line w F []) (Line w F []))
      (fun _ hs => P3WideRead.branch_st (fun _ _ h => h) (fun _ _ h => h) hs)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (line_stable w F []) (hoare_skip fun _ h => h) ?_)
    refine hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_push (by decide)) [])) ?_
    exact hoare_weaken (fun _ h => h) (fun _ ⟨_, h, _⟩ => h.elim) (fun _ h => fin_false_to_finOut h)
      (hoare_callFn_ex (Pg := fun _ => False) fin_halt verifierJ128_reject_lt verifierJ128_reject_at
        fun h => reject_sound _ _ h)
  refine hoare_seq (check (ev_eq (ev_cdl (ev_push (by decide))) (ev_push (by decide)))) fun s ⟨_, hs⟩ => ?_
  refine (hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_) s hs
  let n := wordAt' ctx.calldata 100
  let H := upd F rKt (word n)
  have len : val H rKt = n := val_word F rKt (wordAt_lt _ _)
  refine hoare_seq (check (ev_lt (ev_ld (by decide) len) (ev_push (by decide)))) fun s ⟨hn, hs⟩ => ?_
  have hn := bit_ne.mp hn
  refine (hoare_seq (check (ev_isz (ev_gt (ev_add (ev_push (by decide)) (ev_ld (by decide) len)
    (by omega)) (ev_size (by omega))))) fun s ⟨_, hs⟩ => ?_) s hs
  refine hoare_weaken (fun _ h => h) (fun _ h => ⟨_, h, ?_⟩) (fun _ h => h)
    (prun_sound finOut_halt _ (copy (ev_push (by decide)) (ev_push (by decide)) (ev_ld (by decide) len) [])) s hs
  rw [val_far (by decide), len]
  have h := rd_upd_same H mFrontBig (packetOf ctx.calldata)
  rw [show (packetOf ctx.calldata).length = n from range_length _ _ _] at h
  exact h

/-- Retain the completed evaluation, not just the existence of some memory. -/
theorem checkedFront (hl : ctx.calldata.length < 2 ^ 128) :
    Checks ctx w F (fun t => Bound ctx.calldata ∧ Line w (mb t.machine.memory) [] t ∧
      ∃ s : Frame.State, s.world = w ∧ s.machine.stack = [] ∧
        evalStmt stagedJ128.fns ctx stagedJ128.fns.size (seqList [parseEnvelope, bindEnvelope, frontRun]) 0 s = .cont t)
      P (seqList [parseEnvelope, bindEnvelope, frontRun]) := by
  have h : Checks ctx w F (fun t => Bound ctx.calldata ∧ ∃ G, Line w G [] t)
      P (seqList [parseEnvelope, bindEnvelope, frontRun]) := by
    simp only [seqList]
    refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (parse_sound verifierJ128_reject_at verifierJ128_reject_lt hl F)) fun s ⟨_, hp, hs⟩ => ?_
    refine (hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (bind_sound verifierJ128_reject_at verifierJ128_reject_lt hp)) fun t ⟨b, G, ht⟩ => ?_) s hs
    exact hoare_weaken (fun _ h => h) (fun _ h => ⟨b, h⟩) (fun _ h => h) frontRun_line t ht
  intro s hs
  have hh := h s hs
  cases he : evalStmt keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size
      (seqList [parseEnvelope, bindEnvelope, frontRun]) 0 s with
  | halt o => rw [he] at hh; exact hh
  | cont t =>
    rw [he] at hh
    obtain ⟨b, _, ht⟩ := hh
    exact ⟨b, ⟨ht.1, rfl, ht.2.2⟩, s, hs.1, List.map_eq_nil_iff.mp hs.2.2, he⟩

theorem stageFront_sound (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 stageSig).toNat) :
    Checks ctx w F (fun _ => False) (Result ctx w pc) stageFront := by
  unfold stageFront
  simp only [seqList]
  refine hoare_seq (need_sload_pcs verifierJ128_reject_at verifierJ128_reject_lt) fun s ⟨_, hs⟩ => ?_
  refine (hoare_seq (checkedFront hl) fun t ⟨hb, ht, s₀, hw, st, run⟩ => ?_) s hs
  obtain ⟨G, hG⟩ := pcsCallData_run ctx.calldata (mb t.machine.memory)
  refine (hoare_seq (prun_sound finOut_halt _ hG) ?_) t ht
  refine hoare_seq bindPacket_sound fun u ⟨H, hu, _, hk, nz⟩ => ?_
  have prep : Prepared ctx w (rd G mFrontBig (val G rKt)) := ⟨hb, s₀, t, G, hw, st, run, hG, rfl⟩
  unfold sstore
  simp only [seqList]
  refine (hoare_seq (hoare_seq (prun_sound finOut_halt _ (ev_push (by decide) []))
    (hoare_seq (prun_sound finOut_halt _ (hk [1])) (Wp.line_sstore finOut_halt _ 1 []))) fun a ⟨_, ha⟩ => ?_) u hu
  refine (hoare_seq (prun_sound finOut_halt _ (ev_push (by decide) [])) ?_) a ha
  refine hoare_seq (prun_sound finOut_halt _ (ev_push (by decide) _)) ?_
  refine hoare_halt fun x hx => ?_
  rcases Wp.return_out (hidden := 0) (ctx := ctx) hx with ⟨_, _, hr⟩ | ⟨_, hr, hw'⟩
  · rw [hr]; trivial
  · rw [hr]; exact Or.inl ⟨sel, _, prep, nz, hw'⟩

theorem finalizePcs_sound (hl : ctx.calldata.length < 2 ^ 128) (hd : PcsDeployed ctx w pc)
    (tag : tagged ctx.calldata) :
    Checks ctx w F (fun _ => False) (Result ctx w pc) finalizePcs := by
  unfold finalizePcs
  simp only [seqList]
  refine hoare_seq (need_sload_pcs verifierJ128_reject_at verifierJ128_reject_lt) fun s ⟨init, hs⟩ => ?_
  refine (hoare_seq (loadPacket_sound hl) fun s ⟨G, hs, msg⟩ => ?_) s hs
  refine (hoare_seq bindPacket_sound fun t ⟨H, ht, data, hk, nz⟩ => ?_) s hs
  refine (hoare_seq (need_slot hk verifierJ128_reject_at verifierJ128_reject_lt) fun u ⟨stored, hu⟩ => ?_) t ht
  refine (hoare_seq (invokePcs_sound verifierJ128_reject_at verifierJ128_reject_lt verifierJ128_fns_noFinish hd init)
    fun v ⟨yes, _, hv⟩ => ?_) u hu
  rw [data, msg] at yes
  rw [msg] at stored nz
  exact returnOne_sound (.inr ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨nz, stored, yes⟩, fun h => (h tag).elim⟩⟩) v hv

theorem dispatch {off : Nat} {sig : String} {yes no : EvmStmt} (ho : off < 2 ^ 256)
    (take : wordAt' ctx.calldata off / 2 ^ 224 = (abiSelector32 sig).toNat →
      Checks ctx w F (fun _ => False) P yes)
    (skip : wordAt' ctx.calldata off / 2 ^ 224 ≠ (abiSelector32 sig).toNat →
      Checks ctx w F (fun _ => False) P no) :
    Checks ctx w F (fun _ => False) P (ifThenElse (hasSelector off sig) yes no) := by
  have ev := ev_eq (ev_shr (ev_cdl (ev_push (cd := ctx.calldata) (F := F) ho))
    (show 224 < 2 ^ 256 by decide)) (ev_push (show (abiSelector32 sig).toNat < 2 ^ 256 from
      Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
  rw [Nat.shiftRight_eq_div_pow] at ev
  refine hoare_seq (prun_sound finOut_halt _ (ev [])) ?_
  by_cases h : wordAt' ctx.calldata off / 2 ^ 224 = (abiSelector32 sig).toNat
  · exact hoare_weaken (P := Branch (Line w F []) (fun _ => False))
      (fun _ hs => P3WideRead.branch_st (fun _ _ h => h) (fun hc _ _ => by simp [h] at hc) hs)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun _ _ h _ _ => h) (take h) (fun _ h => h.elim))
  · exact hoare_weaken (P := Branch (fun _ => False) (Line w F []))
      (fun _ hs => P3WideRead.branch_st (fun hc _ _ => by simp [h] at hc) (fun _ _ h => h) hs)
      (fun _ h => h) (fun _ h => h)
      (hoare_if finOut_halt (fun _ _ h _ _ => h) (fun _ h => h.elim) (skip h))

theorem main_sound (hl : ctx.calldata.length < 2 ^ 128) (hd : PcsDeployed ctx w pc) :
    Checks ctx w F (fun _ => False) (Result ctx w pc) stagedJ128.main := by
  unfold stagedJ128
  refine dispatch (by decide) (stageFront_sound hl) fun _ => ?_
  refine dispatch (by decide) (fun _ => ?_) fun notVerify => ?_
  · refine dispatch (by decide) (finalizePcs_sound hl hd) fun plain => ?_
    simp only [seqList]
    refine hoare_seq (checkedFront hl) fun t ⟨b, ht, _⟩ => ?_
    refine (hoare_seq (callPcs_sound verifierJ128_reject_at verifierJ128_reject_lt verifierJ128_fns_noFinish hd)
      fun s ⟨_, pcs, _, hs⟩ => ?_) t ht
    exact returnOne_sound (.inr ⟨rfl, fun _ => ⟨rfl, fun h => (plain h).elim, fun _ => ⟨b, pcs⟩⟩⟩) s hs
  · refine dispatch (by decide) (fun _ => ?_) fun _ => ?_
    · unfold returnWords
      simp only [List.zipIdx, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, Nat.mul_zero, Nat.add_zero, seqList]
      unfold mstore eSload unOp
      simp only [seqList]
      refine hoare_seq (hoare_seq (hoare_seq (prun_sound finOut_halt _ (ev_push (show slotPcs < 2 ^ 256 by decide) []))
        (Wp.line_sload finOut_halt slotPcs [])) (hoare_seq
          (prun_sound finOut_halt _ (ev_push (show 0x0c00 < 2 ^ 256 by decide) [slot ctx w slotPcs]))
          (prun_sound finOut_halt _ (σ := (upd F 0x0c00 (word (slot ctx w slotPcs)), [])) rfl))) ?_
      refine hoare_seq (prun_sound finOut_halt _ (ev_push (by decide) [])) ?_
      refine hoare_seq (prun_sound finOut_halt _ (ev_push (by decide) _)) ?_
      refine hoare_halt fun x hx => ?_
      rcases Wp.return_out (hidden := 0) (ctx := ctx) hx with ⟨_, _, hr⟩ | ⟨_, hr, hw⟩
      · rw [hr]; trivial
      · rw [hr]
        exact Or.inr ⟨hw, fun eq => (notVerify (eq.trans (by decide +kernel))).elim⟩
    · exact hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => finOut_rev o h)
        (Tactics.revertErr_halts _ _ _ _ _)

/-- Every successful call of the staged verifier's compiled runtime, including
legacy and read-only entry points. -/
theorem runtime {code : ByteArray} {s t : Frame.State} {o : Bytes}
    (comp : stagedJ128.compile = .ok code) (hc : ctx.code = code)
    (empty : s.machine.stack = []) (hl : ctx.calldata.length < 2 ^ 128)
    (hd : PcsDeployed ctx s.world pc) (run : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Result ctx s.world pc o t.world := by
  have h := Tactics.hoare_to_jaune_run comp hc finOut_obs (Q := fun _ => False)
    (fun _ h => h.elim) (main_sound (F := mb s.machine.memory) hl hd) s empty
    ⟨rfl, rfl, by rw [empty]; rfl⟩
  rw [run] at h
  exact h

/-- Finishing invocations of these bytes at one address, interleaved with other
transactions that leave the verifier's slots unchanged. Slot zero is set by creation. -/
inductive History (a : Address) : List Sent → World → Prop where
  | new {w : World} (c : CallContext) (here : c.recipient = a)
      (empty : ∀ k, k ≠ 0 → k < 2 ^ 256 → slot c w k = 0) : History a [] w
  | call {log : List Sent} {s t : Frame.State} {o : Bytes} {code pc : ByteArray}
      (c : CallContext) (before : History a log s.world) (here : c.recipient = a)
      (comp : stagedJ128.compile = .ok code) (hc : c.code = code)
      (empty : s.machine.stack = []) (hl : c.calldata.length < 2 ^ 128)
      (hd : PcsDeployed c s.world pc) (run : Frame.run ⟨0, c, s⟩ = .ok (.finished o t)) :
      History a ((c, s.world) :: log) t.world
  | other {log : List Sent} {w w' : World} (c : CallContext) (before : History a log w)
      (here : c.recipient = a) (same : ∀ k, slot c w' k = slot c w k) : History a log w'

/-- A nonzero marker came from an actual earlier front at this address, even when
other relayers have staged their own proofs in between. -/
theorem origin {a : Address} {log : List Sent} {k : Nat}
    (hist : History a log w) (here : ctx.recipient = a)
    (nz : k ≠ 0) (lt : k < 2 ^ 256) (stored : slot ctx w k ≠ 0) :
    ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
      ∃ msg, Prepared x.1 x.2 msg ∧ key x.1.calldata msg = k := by
  induction hist with
  | new c addr empty =>
    rw [slot_congr (here.trans addr.symm), empty k nz lt] at stored
    contradiction
  | other c _ addr same ih =>
    apply ih
    rwa [slot_congr (here.trans addr.symm), same, slot_congr (addr.trans here.symm)] at stored
  | call c _ addr comp hc empty hl hd run ih =>
    rcases runtime comp hc empty hl hd run with ⟨sel, msg, prep, _, hw⟩ | ⟨hw, _⟩
    · rw [hw, slot_congr (here.trans addr.symm), Wp.slot_write,
        Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (show key c.calldata msg < 2 ^ 256 from keccak_lt _)] at stored
      by_cases eq : key c.calldata msg = k
      · exact ⟨_, List.mem_cons_self, sel, msg, prep, eq⟩
      · rw [if_neg eq, slot_congr (addr.trans here.symm)] at stored
        obtain ⟨x, mem, h⟩ := ih stored
        exact ⟨x, List.mem_cons_of_mem _ mem, h⟩
    · rw [hw] at stored
      obtain ⟨x, mem, h⟩ := ih stored
      exact ⟨x, List.mem_cons_of_mem _ mem, h⟩

/-- The staged runtime and its pinned commitment verifier at the time of admission. -/
structure Deployment (p : Params) (ctx : CallContext) (w : World) (pc : ByteArray) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  slab : ∃ code, stagedJ128.compile = .ok code ∧ RunsCode ctx w p.verifier code
  pcs : ∀ c : CallContext, c.recipient = (Nat.toU256 p.verifier).toAddress →
    c.block = ctx.block → PcsDeployed c w pc

/-- The hashes in the gate's actual call and the earlier front have the same preimage
unless these two specific strings collide. -/
def Matches (log : List Sent) (vk sr : Nat) (packet : Bytes) : Prop :=
  ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
    wordAt' x.1.calldata 4 = vk ∧ wordAt' x.1.calldata 36 = sr ∧ Prepared x.1 x.2 packet

def Clash (log : List Sent) (vk sr : Nat) (packet : Bytes) : Prop :=
  ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
    ∃ msg, Prepared x.1 x.2 msg ∧ key x.1.calldata msg = marker vk sr packet ∧
      abi [wordAt' x.1.calldata 4, wordAt' x.1.calldata 36] ++ msg ≠ abi [vk, sr] ++ packet

theorem marker_cases {log : List Sent} {vk sr : Nat} {packet : Bytes}
    (hv : vk < 2 ^ 256) (hs : sr < 2 ^ 256)
    (prior : ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
      ∃ msg, Prepared x.1 x.2 msg ∧ key x.1.calldata msg = marker vk sr packet) :
    Matches log vk sr packet ∨ Clash log vk sr packet := by
  obtain ⟨x, mem, sel, msg, prep, eq⟩ := prior
  by_cases same : abi [wordAt' x.1.calldata 4, wordAt' x.1.calldata 36] ++ msg = abi [vk, sr] ++ packet
  · simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at same
    have split : ∀ {a b : Nat} {xs ys : Bytes}, a < 2 ^ 256 → b < 2 ^ 256 →
        word a ++ xs = word b ++ ys → a = b ∧ xs = ys := by
      intro a b xs ys ha hb e
      have head := congrArg (fun l : Bytes => Bytes.toNat (l.take 32)) e
      simp only [List.take_left' (word_length _), toNat_word ha, toNat_word hb] at head
      subst b
      exact ⟨rfl, List.append_cancel_left e⟩
    obtain ⟨v, tail⟩ := split (wordAt_lt _ _) hv same
    obtain ⟨r, rfl⟩ := split (wordAt_lt _ _) hs tail
    exact .inl ⟨x, mem, sel, v, r, prep⟩
  · exact .inr ⟨x, mem, sel, msg, prep, eq, same⟩

variable {p : Params} {log : List Sent}

/-- The gate's static call executed this exact packet on the PCS contract. A matching
front exists in the earlier call history or the two calls exhibit a Keccak collision. -/
theorem accepted {seq root anchor : Nat} {packet : Bytes}
    (hd : Deployment p ctx w pc) (hist : History (Nat.toU256 p.verifier).toAddress log w)
    (tag : wordAt' packet 0 / 2 ^ 224 = (abiSelector32 openingSig).toNat)
    (yes : WhirOrderGate.AcceptedBy p ctx w seq root anchor packet) :
    keccakSlabPcsProg.compile = .ok pc ∧ PacketAccepted packet w pc ∧
    (Matches log p.vk (WhirOrderGate.statementsRoot p seq root anchor) packet ∨
      Clash log p.vk (WhirOrderGate.statementsRoot p seq root anchor) packet) := by
  let sr := WhirOrderGate.statementsRoot p seq root anchor
  have srlt : sr < 2 ^ 256 := keccak_lt _
  obtain ⟨code, comp, hc, plain, pre⟩ := hd.slab
  obtain ⟨_, _, _, small, _, ran⟩ := yes
  have len : (callInput Erc8551.Sel.verifyReceipt [p.vk, sr, 96, packet.length] packet).length < 2 ^ 128 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨c, s, o, t, input, codeEq, stack, hw, run, _, _, _, addr, blockEq, _⟩ :=
    ran.child hd.stateGas (Nat.lt_trans len (by decide)) (by decide) (by rw [hc]; exact plain) pre
  have pcs := hd.pcs c addr blockEq
  have res := runtime comp (codeEq.trans hc) stack (by rw [input]; exact len) (by rw [hw]; exact pcs) run
  rw [hw] at res
  obtain ⟨s0, vk, rt, n, bytes⟩ := input_words p.small.2.1 srlt packet (by omega)
  have sel : selector c.calldata = Erc8551.Sel.verifyReceipt := by rw [input]; exact s0
  have kind : tagged c.calldata := by
    unfold tagged wordAt'
    rw [input, show (132 : Nat) = 132 + 0 from rfl, bytes 0 32]
    exact tag
  have msg : packetOf c.calldata = packet := by
    unfold packetOf
    rw [input, n, show (132 : Nat) = 132 + 0 from rfl, bytes 0 packet.length]
    simp [range, List.sliceD, List.takeD_eq_take]
  rcases res with ⟨bad, _⟩ | ⟨_, ok⟩
  · exact absurd (sel.symm.trans bad) (by decide +kernel)
  obtain ⟨nz, stored, opened⟩ := (ok sel).2.1 kind
  rw [msg] at nz stored opened
  have k : key c.calldata packet = marker p.vk sr packet := by rw [key, input, vk, rt]
  rw [k] at stored nz
  exact ⟨pcs.compiled, opened, marker_cases p.small.2.1 srlt (origin hist addr nz (keccak_lt _) stored)⟩

/-- End-to-end admission on the compiled bytes. The sequence, records root and
authorized anchor are read from this gate call. Only the concrete collision alternative
can separate the accepted opening from the front that was staged for those values. -/
theorem admit_staged_sound {s t : Frame.State} {o : Bytes}
    (r : OrderEscrow.Runs (WhirOrderGate.gate p) ctx s)
    (sel : WhirOrderGate.selOf ctx = WhirOrderGate.Sel.admitBatch)
    (hd : Deployment p ctx s.world pc)
    (hist : History (Nat.toU256 p.verifier).toAddress log s.world)
    (tag : wordAt' (WhirOrderGate.proofOf ctx) 0 / 2 ^ 224 = (abiSelector32 openingSig).toNat)
    (run : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    let packet := WhirOrderGate.proofOf ctx
    let sr := WhirOrderGate.statementsRoot p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68)
    WhirOrderGate.isAnchor ctx s.world (at_ ctx 68) ∧
    WhirOrderGate.isRoot ctx t.world (at_ ctx 4) ∧
    WhirOrderGate.latest ctx t.world = max (WhirOrderGate.latest ctx s.world) (at_ ctx 36) ∧
    keccakSlabPcsProg.compile = .ok pc ∧ PacketAccepted packet s.world pc ∧
    (Matches log p.vk sr packet ∨ Clash log p.vk sr packet) := by
  obtain ⟨anc, root, high, yes⟩ := WhirOrderGate.admitBatch_checked r sel run
  exact ⟨anc, root, high, accepted hd hist tag yes⟩

#assert_std_axioms need_slot need_sload_pcs invokePcs_sound check bindPacket_sound loadPacket_sound checkedFront stageFront_sound finalizePcs_sound dispatch main_sound runtime origin marker_cases accepted admit_staged_sound

end Crank

end Dreggference.Evm.KeccakSlab.Sound
