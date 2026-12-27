-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SolanaRecordsWprg
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs
import Dreggference.Evm.KeccakSlabBinding
import Dreggference.Evm.KeccakSlabConstraints
import Dreggference.Evm.Erc8551Envelope
import Dreggference.Evm.Erc8551Meaning
import Dreggference.Evm.CompileSoundLocated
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
  3. `PcsAccepted ctx s pcsCode` identifies the verifier's post-front memory, packet and
     spawned PCS child. Its reply has at least 32 bytes, beginning with `word 1`, and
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
* `settled_of_checked_log`: for a receiver with the bank hashes, replay the traces and check the registered digests against its own batch list.

**Without that replay the proof system's soundness remains a separate assumption.** `Opened` retains the gate's
static call, its verifier child and the PCS child spawned on the bytes assembled by that verifier.
No theorem goes from that answer to a trace: `accepts_bound` and the evaluation of the constraints are about what the bytes compute,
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

section Calls
variable {ctx : CallContext} {fns : Array EvmFn} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop}

/-- Reached entries in a structured execution. Descending to a right operand requires the
left operand to have actually continued. Branches retain every dispatch step. -/
inductive Visit (fns : Array EvmFn) (ctx : CallContext) (rank hidden : Nat)
    (body : EvmStmt) (start : Frame.State) : EvmStmt → Frame.State → Prop where
  | root : Visit fns ctx rank hidden body start body start
  | left {a b s} (atSeq : Visit fns ctx rank hidden body start (.seq a b) s) :
      Visit fns ctx rank hidden body start a s
  | right {a b s t} (atSeq : Visit fns ctx rank hidden body start (.seq a b) s)
      (run : evalStmt fns ctx rank a hidden s = .cont t) :
      Visit fns ctx rank hidden body start b t
  | yes {a b s i j k iz} (atIf : Visit fns ctx rank hidden body start (.ifNz a b) s)
      (h1 : stepGlueIszero ctx (padHiddenStack hidden s) = .ok i) (h2 : stepGluePush2 i 0 = .ok j)
      (h3 : stepGlueJumpi j = .ok (iz, k)) (hz : iz = 0) :
      Visit fns ctx rank hidden body start a (stripHiddenStack hidden k)
  | no {a b s i j k iz l} (atIf : Visit fns ctx rank hidden body start (.ifNz a b) s)
      (h1 : stepGlueIszero ctx (padHiddenStack hidden s) = .ok i) (h2 : stepGluePush2 i 0 = .ok j)
      (h3 : stepGlueJumpi j = .ok (iz, k)) (hz : iz ≠ 0) (h4 : stepGlueJumpdest k = .ok l) :
      Visit fns ctx rank hidden body start b (stripHiddenStack hidden l)

variable {body : EvmStmt} {start : Frame.State}

/-- Keep the precise input of the next statement when composing two partial correctness proofs. -/
private theorem visit_seq {P M Q : Frame.State → Prop} {a b : EvmStmt}
    (ha : EvmHoare fns ctx rank hidden P M R a)
    (hb : EvmHoare fns ctx rank hidden (fun s => M s ∧ Visit fns ctx rank hidden body start b s) Q R b) :
    EvmHoare fns ctx rank hidden (fun s => P s ∧ Visit fns ctx rank hidden body start (.seq a b) s)
      Q R (.seq a b) := by
  intro s hs
  unfold evalStmt
  have left := ha s hs.1
  cases h : evalStmt fns ctx rank a hidden s with
  | halt o => rw [h] at left; exact left
  | cont t => rw [h] at left; exact hb t ⟨left, hs.2.right h⟩

open ViewCall in
private theorem visit_if (hR : HaltOk R) {Pt Pe : Frame.State → Prop} {t e : EvmStmt}
    (ht : EvmHoare fns ctx rank hidden (fun s => Pt s ∧ Visit fns ctx rank hidden body start t s)
      (fun _ => False) R t)
    (he : EvmHoare fns ctx rank hidden (fun s => Pe s ∧ Visit fns ctx rank hidden body start e s)
      (fun _ => False) R e) :
    EvmHoare fns ctx rank hidden (fun s => Branch Pt Pe s ∧ Visit fns ctx rank hidden body start (.ifNz t e) s)
      (fun _ => False) R (.ifNz t e) := by
  intro s hs
  obtain ⟨⟨c, rest, hst, hbr⟩, v⟩ := hs
  simp only [evalStmt]
  cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
  | error x => obtain ⟨a, u, rfl⟩ := glue_iszero_err h1; exact hR a u
  | ok sIz =>
    obtain ⟨e1, k1⟩ := glue_iszero_ok h1 (by rw [pad_stack, hst]; rfl)
    simp only
    cases h2 : stepGluePush2 sIz 0 with
    | error x => obtain ⟨a, u, rfl⟩ := glue_push2_err h2; exact hR a u
    | ok sP2 =>
      obtain ⟨e2, k2⟩ := glue_push2_ok h2
      simp only
      cases h3 : stepGlueJumpi sP2 with
      | error x => obtain ⟨a, u, rfl⟩ := glue_jumpi_err h3; exact hR a u
      | ok p =>
        obtain ⟨iz, sJi⟩ := p
        obtain ⟨d, r3, e3, f3, k3⟩ := glue_jumpi_ok h3
        rw [e2, e1] at e3
        injection e3 with _ e3
        injection e3 with ec e3
        have kc := k1.trans (k2.trans k3)
        simp only
        by_cases hz : iz = 0
        · simp only [hz, ↓reduceIte]
          have hc0 : c ≠ 0 := by
            intro e; rw [e, hz] at ec; exact absurd ec (by decide)
          obtain ⟨kJ, eJ⟩ := keep_pad_strip kc (l := rest) (by rw [f3, ← e3]; rfl)
          have spec := ht _ ⟨(hbr _ kJ eJ).1 hc0, v.yes h1 h2 h3 hz⟩
          cases hev : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
          | halt out => rw [hev] at spec; exact spec
          | cont sT => rw [hev] at spec; exact False.elim spec
        · simp only [hz, ↓reduceIte]
          have hc0 : c = 0 := Classical.byContradiction fun hne => by
            apply hz; rw [← ec]; simp [U256.eqCheck, hne]
          cases h4 : stepGlueJumpdest sJi with
          | error x => obtain ⟨a, u, rfl⟩ := glue_jumpdest_err h4; exact hR a u
          | ok s4 =>
            obtain ⟨e4, k4⟩ := glue_jumpdest_ok h4
            obtain ⟨kJ, eJ⟩ := keep_pad_strip (kc.trans k4) (l := rest) (by rw [e4, f3, ← e3]; rfl)
            have spec := he _ ⟨(hbr _ kJ eJ).2 hc0, v.no h1 h2 h3 hz h4⟩
            simp only
            cases hev : evalStmt fns ctx rank e hidden (stripHiddenStack hidden s4) with
            | halt out => rw [hev] at spec; exact spec
            | cont sE => rw [hev] at spec; exact False.elim spec

end Calls

section Compiled
variable {fns : Array EvmFn} {ctx : CallContext} {basePc : Nat}
  {s i j k : Frame.State} {iz : U256} {thenS elseS : EvmStmt}

/-- Follow the selector branch in the emitted code. The structured evaluator pushes
zero for a jump target. The actual PUSH2 pushes the checked destination, which JUMPI
consumes before entering the selected body. -/
private theorem located_branch
    (h : Located fns ctx basePc (.ifNz thenS elseS) s)
    (h1 : stepGlueIszero ctx (padHiddenStack 0 s) = .ok i) (h2 : stepGluePush2 i 0 = .ok j)
    (h3 : stepGlueJumpi j = .ok (iz, k)) :
    (iz = 0 → ∃ pc, RunPrefix ⟨basePc, ctx, s⟩ ⟨pc, ctx, k⟩ ∧ Located fns ctx pc thenS k) ∧
    (iz ≠ 0 → ∀ l, stepGlueJumpdest k = .ok l →
      ∃ pc, RunPrefix ⟨basePc, ctx, s⟩ ⟨pc, ctx, l⟩ ∧ Located fns ctx pc elseS l) := by
  obtain ⟨fnOffsets, out, hf, hChk, ⟨hAt⟩⟩ := h
  unfold checkStmtStack at hChk
  by_cases hZero : s.machine.stack.length < 1
  · simp [hZero] at hChk
  simp only [hZero, ↓reduceIte, bind, Except.bind] at hChk
  cases hChkT : checkStmtStack fns.size thenS (s.machine.stack.length - 1) with
  | error _ => rw [hChkT] at hChk; cases hChk
  | ok rThen =>
    rw [hChkT] at hChk
    cases hChkE : checkStmtStack fns.size elseS (s.machine.stack.length - 1) with
    | error _ => rw [hChkE] at hChk; cases hChk
    | ok rElse =>
      let lThen := stmtByteSize thenS
      let lElse := stmtByteSize elseS
      let thenPc := basePc + 5
      let elsePc := basePc + 9 + lThen
      let joinPc := basePc + 10 + lThen + lElse
      have wt := emitStmt_wfCode fnOffsets _ _ _ hChkT thenPc
      have we := emitStmt_wfCode fnOffsets _ _ _ hChkE (elsePc + 1)
      have cap := hAt.offset_lt_65536
      have len : (emitStmt fnOffsets (.ifNz thenS elseS) basePc).length = 11 + lThen + lElse :=
        emitStmt_length fnOffsets (.ifNz thenS elseS) basePc
      have lt : elsePc < 65536 := by omega
      have full : CodeAt ctx.code basePc
          ([0x15] ++ (encodePush2 elsePc ++ ([0x57] ++ (emitStmt fnOffsets thenS thenPc ++
            (encodePush2 joinPc ++ ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])))))))) := by
        simpa [emitStmt, List.append_assoc] using hAt
      have wd : wfCode ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b])) = true :=
        wfCode_append rfl (wfCode_append we rfl)
      have wj : wfCode ([0x56] ++ ([0x5b] ++ (emitStmt fnOffsets elseS (elsePc + 1) ++ [0x5b]))) = true :=
        wfCode_append rfl wd
      have wend := wfCode_append (encodePush2_wfCode joinPc) wj
      have wthen := wfCode_append wt wend
      have wji := wfCode_append (a := [0x57]) rfl wthen
      have atPush := full.right rfl (wfCode_append (encodePush2_wfCode elsePc) wji)
      have atJump := atPush.right (encodePush2_wfCode _) wji
      have atT := atJump.right rfl wthen
      have atSkip := atT.right wt wend
      have atDest := (atSkip.right (encodePush2_wfCode _) wj).right rfl wd
      simp only [List.length_cons, List.length_nil, encodePush2_length, emitStmt_length] at atPush atJump atT atDest
      rw [show basePc + 1 + 3 + 1 + stmtByteSize thenS + 3 + 1 = elsePc by unfold elsePc lThen; omega] at atDest
      have atE := (atDest.right rfl (wfCode_append we rfl)).left we
      rw [padHiddenStack_zero] at h1
      have hs : ∃ u r, s.machine.stack = u :: r := List.exists_cons_of_ne_nil (by
        intro e; rw [e] at hZero; exact hZero (by decide))
      obtain ⟨u, r, hs⟩ := hs
      have hi := (ViewCall.glue_iszero_ok h1 hs).1
      have hj := (ViewCall.glue_push2_ok h2).1
      obtain ⟨_, rest, hstack, hk, _⟩ := ViewCall.glue_jumpi_ok h3
      rw [hj] at hstack
      have hi' := (List.cons.inj hstack).2
      have hr : k.machine.stack.length = s.machine.stack.length - 1 := by
        rw [hi] at hi'
        rw [hk, hs, (List.cons.inj hi').2]
        simp
      have izStep := jaune_run_at_iszero (s := s) full
      rw [h1] at izStep
      have pushStep := jaune_run_at_push2 (s := i) atPush lt
      have suf := stepGluePush2_suffix i (Nat.toU256 elsePc) 0 i.machine.stack [] [] rfl
      simp only [List.append_nil, setStateStack_self, h2] at suf
      cases hp : stepGluePush2 i (Nat.toU256 elsePc) with
      | error e => rw [hp] at suf; exact False.elim suf
      | ok y =>
        rw [hp] at suf pushStep
        obtain ⟨b, hy, hj'⟩ := suf
        rw [hi'] at hy hj'
        rw [hj'] at h3
        rw [hy] at pushStep
        have hjump : stepGlueJumpi (setStateStack b (Nat.toU256 elsePc :: iz :: rest)) = .ok (iz, k) := by
          simp only [stepGlueJumpi, state_pop_setStateStack] at h3 ⊢
          exact h3
        have jumpStep := jaune_run_at_jumpi (base := b) (cond := iz) (restStk := rest)
          atJump lt atDest.jumpable
        rw [hjump] at jumpStep
        have route := RunPrefix.trans (RunPrefix.trans izStep pushStep) jumpStep.2
        constructor
        · intro hz
          simp only [hz, ↓reduceIte] at route
          exact ⟨_, route, fnOffsets, _, hf, by rw [hr]; exact hChkT, ⟨atT.left wt⟩⟩
        · intro hz l hd
          simp only [hz, ↓reduceIte] at route
          have destStep := jaune_run_at_jumpdest (s := k) atDest
          rw [hd] at destStep
          exact ⟨_, route.trans destStep, fnOffsets, _, hf,
            by rw [(ViewCall.glue_jumpdest_ok hd).1, hr]; exact hChkE, ⟨atE⟩⟩

/-- Every recorded visit is a prefix of the compiled execution from the same frame. -/
theorem Visit.compiled {body target : EvmStmt} {start t : Frame.State}
    (v : Visit fns ctx fns.size 0 body start target t)
    (h : Located fns ctx basePc body start) :
    ∃ pc, RunPrefix ⟨basePc, ctx, start⟩ ⟨pc, ctx, t⟩ ∧ Located fns ctx pc target t := by
  induction v with
  | root => exact ⟨_, .refl, h⟩
  | left _ ih =>
    obtain ⟨_, run, here⟩ := ih
    exact ⟨_, run, here.left⟩
  | right _ e ih =>
    obtain ⟨_, run, here⟩ := ih
    exact ⟨_, run.trans (here.left.advance e), here.right e⟩
  | yes _ h1 h2 h3 hz ih =>
    obtain ⟨_, run, here⟩ := ih
    obtain ⟨_, jump, branch⟩ := (located_branch here h1 h2 h3).1 hz
    rw [stripHiddenStack_zero]
    exact ⟨_, run.trans jump, branch⟩
  | no _ h1 h2 h3 hz h4 ih =>
    obtain ⟨_, run, here⟩ := ih
    obtain ⟨_, jump, branch⟩ := (located_branch here h1 h2 h3).2 hz _ h4
    rw [stripHiddenStack_zero]
    exact ⟨_, run.trans jump, branch⟩

end Compiled

/-- The child selected by `via` ran on exactly these bytes. The caller checks the first
word and a lower bound on the reply length. No condition on trailing bytes is needed. -/
def PacketAcceptedVia (packet : Bytes) (w : World) (pcsCode : ByteArray)
    (via : CallContext → Frame.State → Prop) : Prop :=
  ∃ (ctxP : CallContext) (sP : Frame.State) (oP : Bytes) (xP xP' : Frame.State),
    via ctxP sP ∧ ctxP.calldata = packet ∧ ctxP.code = pcsCode ∧ sP.machine.stack = [] ∧ sP.world = w ∧
    Frame.run ⟨0, ctxP, sP⟩ = .ok (.finished oP xP) ∧
    keccakSlabPcsProg.eval ctxP sP = .ok (.finished oP xP') ∧
    32 ≤ oP.length ∧ oP.take 32 = word 1 ∧ xP.world = w

/-- The staged protocol can project away the invocation site while retaining the packet. -/
def PacketAccepted (packet : Bytes) (w : World) (pcsCode : ByteArray) : Prop :=
  PacketAcceptedVia packet w pcsCode (fun _ _ => True)

def FromCall (fns : Array EvmFn) (ctx : CallContext) (rank hidden : Nat)
    (body : EvmStmt) (start : Frame.State) (c : CallContext) (s : Frame.State) : Prop :=
  ∃ u, Visit fns ctx rank hidden body start (.prim (.coreOp 0xfa)) u ∧
    P3AirInvoke.Spawned ctx (padHiddenStack hidden u) c s

theorem invokePcs_sound {body : EvmStmt} {start : Frame.State} {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {G : Nat → UInt8} {pcsCode : ByteArray} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank)
    (hnf : fns.all (fun f => noFinish f.body) = true)
    (hpcs : PcsDeployed ctx w pcsCode) (hInit : slot ctx w slotPcs ≠ 0) :
    EvmHoare fns ctx rank hidden (fun s => Line w G [] s ∧ Visit fns ctx rank hidden body start invokePcs s)
      (fun s => PacketAcceptedVia (rd G mFrontBig (val G rKt)) w pcsCode
        (fun c u => FromCall fns ctx rank hidden body start c u ∧
          c.recipient = (Nat.toU256 (slot ctx w slotPcs)).toAddress) ∧ ∃ H, Line w H [] s)
      (FinOut P) invokePcs := by
  unfold invokePcs
  simp only [seqList]
  let G0 := upd G 0x0c00 (word 0)
  refine visit_seq (prun_sound finOut_halt _ (store (cd := ctx.calldata) (F := G) (by decide) (ev_push (by decide)) [])) ?_
  -- Push the 6 STATICCALL arguments in reverse: 32, 0x0c00, ld rKt, mFrontBig, sload slotPcs, gas
  refine visit_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show 32 < 2 ^ 256 by decide) [])) ?_
  refine visit_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show 0x0c00 < 2 ^ 256 by decide) [32])) ?_
  refine visit_seq (prun_sound finOut_halt _ (ev_ld (cd := ctx.calldata) (F := G0) (show rKt < 2 ^ 256 by decide) rfl [0x0c00, 32])) ?_
  refine visit_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show mFrontBig < 2 ^ 256 by decide) [val G0 rKt, 0x0c00, 32])) ?_
  refine visit_seq (hoare_seq (prun_sound finOut_halt _ (ev_push (cd := ctx.calldata) (F := G0) (show slotPcs < 2 ^ 256 by decide) [mFrontBig, val G0 rKt, 0x0c00, 32]))
    (Wp.line_sload finOut_halt slotPcs [mFrontBig, val G0 rKt, 0x0c00, 32])) ?_
  refine visit_seq (P3OrdinaryFetch.line_gas finOut_halt [slot ctx w slotPcs, mFrontBig, val G0 rKt, 0x0c00, 32]) ?_
  rintro u ⟨⟨g, hg⟩, vu⟩
  -- Execute STATICCALL (0xfa)
  refine (hoare_seq (P3AirInvoke.line_call_from
      (P := Visit fns ctx rank hidden body start (.prim (.coreOp 0xfa)))
      (Q := FromCall fns ctx rank hidden body start)
      (fun u _ _ v h => ⟨u, v, h⟩) finOut_halt (fun _ => trivial) hpcs.stateGas g (slot ctx w slotPcs)
      mFrontBig (val G0 rKt) 0x0c00 32 (hpcs.code hInit) hpcs.plain (hpcs.notPrecompile hInit)) ?_) u ⟨hg, vu.left⟩
  intro s1 hs1
  rcases hs1 with ⟨w', F', hs1⟩ | ⟨ctxP, sP, oP, xP, site, recipient, hcdP, hcodeP, hstkP, hwP, hrunP, hs1⟩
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
    exact ⟨⟨ctxP, sP, oP, xP, xP', ⟨site, recipient⟩, hCdSame, hcodeP, hstkP, hwP, hrunP, hxEval, hlenO, hword1, hxW⟩, H, ht⟩

/-- The packet is constructed from this input memory, and the child is the one
spawned inside this evaluation of `callPcs`. -/
def CalledPcs (fns : Array EvmFn) (ctx : CallContext) (rank hidden : Nat)
    (start : Frame.State) (F : Nat → UInt8) (w : World) (pcsCode : ByteArray) : Prop :=
  ∃ G, prun ctx.calldata pcsCallData (F, []) = some (G, []) ∧
    PacketAcceptedVia (rd G mFrontBig (val G rKt)) w pcsCode
      (fun c u => FromCall fns ctx rank hidden callPcs start c u ∧
        c.recipient = (Nat.toU256 (slot ctx w slotPcs)).toAddress)

/-- When `callPcs` continues, the initialized slot was used for the actual child,
the first word of the reply was one, and the world is unchanged. -/
theorem callPcs_sound {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
    {w : World} {F : Nat → UInt8} {pcsCode : ByteArray} {P : Bytes → World → Prop}
    (hf : fns[fnReject]? = some fReject) (hr : fnReject < rank)
    (hnf : fns.all (fun f => noFinish f.body) = true)
    (hpcs : PcsDeployed ctx w pcsCode) (start : Frame.State) :
    EvmHoare fns ctx rank hidden (fun s => Line w F [] s ∧ s = start)
      (fun s => slot ctx w slotPcs ≠ 0 ∧ CalledPcs fns ctx rank hidden start F w pcsCode ∧
        ∃ H, Line w H [] s) (FinOut P) callPcs := by
  refine hoare_weaken (P := fun s => Line w F [] s ∧ Visit fns ctx rank hidden callPcs start callPcs s)
    (by rintro _ ⟨h, rfl⟩; exact ⟨h, .root⟩) (fun _ h => h) (fun _ h => h) ?_
  unfold callPcs
  simp only [seqList]
  refine visit_seq (need_sload_pcs hf hr) fun s ⟨⟨hInit, hs⟩, v⟩ => ?_
  obtain ⟨G, hG⟩ := pcsCallData_run ctx.calldata F
  refine (visit_seq (prun_sound finOut_halt _ hG) ?_) s ⟨hs, v⟩
  exact hoare_weaken (fun _ h => h) (fun _ ⟨child, ht⟩ => ⟨hInit, ⟨G, hG, child⟩, ht⟩)
    (fun _ h => h) (invokePcs_sound hf hr hnf hpcs hInit)

/-- When `slotPcs = 0`, `callPcs` cannot continue or finish normally. -/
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

/-- The exact entry into `callPcs` in the verifier execution from `start`. This is the
memory left by dispatch, parsing, binding and `frontRun`. -/
def FrontAccepted (ctx : CallContext) (start : Frame.State) (pcsCode : ByteArray) : Prop :=
  ∃ front : Frame.State,
    Visit keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
      keccakSlabVerifierJ128.main start callPcs front ∧
    CalledPcs keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
      front (mb front.machine.memory) start.world pcsCode

/-- Hoare specification of `keccakSlabVerifierJ128.main` on `verifyReceipt(bytes32,bytes32,bytes)`. -/
theorem main_verifyReceipt_sound {ctx : CallContext} {w : World} {pcsCode : ByteArray}
    (hl : ctx.calldata.length < 2 ^ 128)
    (hsel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (hpcs : PcsDeployed ctx w pcsCode) (F : Nat → UInt8) (start : Frame.State) :
    let Post : Bytes → World → Prop := fun o w' =>
      Bound ctx.calldata ∧ slot ctx w slotPcs ≠ 0 ∧ FrontAccepted ctx start pcsCode ∧ o = abi [1] ∧ w' = w
    EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
      (fun s => Line w F [] s ∧ s = start) (fun _ => False) (FinOut Post) keccakSlabVerifierJ128.main := by
  intro Post
  have hf := verifierJ128_reject_at
  have hr := verifierJ128_reject_lt
  have rejects : ∀ (sig : String) (G : Nat → UInt8) (Q : Frame.State → Prop),
      EvmHoare keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
        (Line w G []) Q (FinOut Post) (revertErr sig) :=
    fun sig G Q => hoare_weaken (fun _ _ => trivial) (fun _ h => h.elim) (fun o h => finOut_rev o h)
      (Tactics.revertErr_halts _ _ _ _ sig)
  have beginRun : ∀ s : Frame.State, Line w F [] s ∧ s = start →
      Line w F [] s ∧ Visit keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size 0
        keccakSlabVerifierJ128.main start keccakSlabVerifierJ128.main s := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, .root⟩
  by_cases ws : start.world = w
  case neg =>
    rintro _ ⟨h, rfl⟩
    exact (ws h.1).elim
  refine hoare_weaken beginRun (fun _ h => h) (fun _ h => h) ?_
  obtain ⟨qe, qo, pow, e⟩ := verifierJ128_eq
  rw [show keccakSlabVerifierJ128.main = (keccakSlabVerifierProg 4 qe qo pow).main by rw [e]]
  unfold keccakSlabVerifierProg selectorDispatch
  simp only [List.foldr, ifThenElse]
  refine visit_seq (prun_sound finOut_halt _ ((ev_lt (KeccakSlab.Binding.ev_size (by omega)) (ev_push (by decide))) [])) ?_
  refine hoare_weaken
    (fun s hs => ⟨P3WideRead.branch_st (fun _ t ht => ht) (fun _ t ht => ht) hs.1, hs.2⟩)
    (fun _ h => h) (fun _ h => h)
    (visit_if (Pt := Line w F []) (Pe := Line w F []) finOut_halt
      (fun s hs => rejects _ _ _ s hs.1) ?_)
  simp only [seqList]
  have sv : Ev ctx.calldata F eCallSelector (selector ctx.calldata) := by
    have := ev_shr (KeccakSlab.Binding.ev_cdl (ev_push (F := F) (cd := ctx.calldata) (show 0 < 2 ^ 256 by decide))) (show 224 < 2 ^ 256 by decide)
    rw [Nat.shiftRight_eq_div_pow] at this; exact this
  have slt : selector ctx.calldata < 2 ^ 256 := by
    have := KeccakSlab.Binding.wordAt_lt ctx.calldata 0; unfold selector; omega
  refine visit_seq (prun_sound finOut_halt _ (store (a := varAddr 0) (by decide) sv [])) ?_
  have v0 : val (upd F (varAddr 0) (word (selector ctx.calldata))) (varAddr 0) = selector ctx.calldata :=
    val_word F _ slt
  generalize upd F (varAddr 0) (word (selector ctx.calldata)) = G at v0 ⊢
  have eq1 := ev_eq (ev_ld (cd := ctx.calldata) (show varAddr 0 < 2 ^ 256 by decide) v0)
    (ev_push (F := G) (cd := ctx.calldata)
      (show (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat < 2 ^ 256 from
        Nat.lt_trans (UInt32.toNat_lt _) (by decide)))
  rw [ite_eq_left hsel] at eq1
  refine visit_seq (prun_sound finOut_halt _ (eq1 [])) ?_
  refine hoare_weaken
    (fun s hs => ⟨P3WideRead.branch_st (fun _ t ht => ht) (fun h _ _ => by cases h) hs.1, hs.2⟩)
    (fun _ h => h) (fun _ h => h)
    (visit_if (Pt := Line w G []) (Pe := fun _ => False) finOut_halt ?_ (fun _ h => h.1.elim))
  refine visit_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (parse_sound hf hr hl G)) fun s ⟨⟨H1, hp, hs⟩, vs⟩ => ?_
  refine (visit_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (bind_sound hf hr hp)) fun s ⟨⟨hb, H2, hs⟩, vs⟩ => ?_) s ⟨hs, vs⟩
  refine (visit_seq frontRun_line fun t ⟨⟨H3, ht⟩, vt⟩ => ?_) s ⟨hs, vs⟩
  refine (hoare_seq (callPcs_sound hf hr verifierJ128_fns_noFinish hpcs t)
    fun u ⟨hInit, hPcs, H4, hu⟩ => ?_) t ⟨ht, rfl⟩
  refine returnOne_sound (P := Post) ⟨hb, hInit, ⟨t, vt.left, ?_⟩, rfl, rfl⟩ u hu
  rw [ht.2.1, ws]
  exact hPcs

/-- Prefixes of the compiled verifier, first to the entry of `callPcs`, then to its
`STATICCALL` opcode. The first state determines the packet. The second determines the
child which ran on that packet and returned a successful first word. -/
def PcsAccepted (ctx : CallContext) (start : Frame.State) (pcsCode : ByteArray) : Prop :=
  ∃ (frontPc : Nat) (front : Frame.State) (G : Nat → UInt8) (pc : Nat) (u : Frame.State),
    RunPrefix ⟨0, ctx, start⟩ ⟨frontPc, ctx, front⟩ ∧
    Located keccakSlabVerifierJ128.fns ctx frontPc callPcs front ∧
    prun ctx.calldata pcsCallData (mb front.machine.memory, []) = some (G, []) ∧
    RunPrefix ⟨frontPc, ctx, front⟩ ⟨pc, ctx, u⟩ ∧
    Jaune.ByteArray.getOp ctx.code pc = some (.next (.message .staticcall)) ∧
    PacketAcceptedVia (rd G mFrontBig (val G rKt)) start.world pcsCode
      (fun c s => P3AirInvoke.Spawned ctx u c s ∧
        c.recipient = (Nat.toU256 (slot ctx start.world slotPcs)).toAddress)

theorem FrontAccepted.compiled {ctx : CallContext} {start : Frame.State} {code pcsCode : ByteArray}
    (h : FrontAccepted ctx start pcsCode) (hc : keccakSlabVerifierJ128.compile = .ok code)
    (hcode : ctx.code = code) (empty : start.machine.stack = []) : PcsAccepted ctx start pcsCode := by
  obtain ⟨front, v, G, built, c, s, o, x, y, ⟨⟨u, v', spawn⟩, recipient⟩, rest⟩ := h
  obtain ⟨frontPc, pref, here⟩ := v.compiled (Located.of_compile hc hcode empty)
  obtain ⟨pc, steps, op⟩ := v'.compiled here
  rw [padHiddenStack_zero] at spawn
  exact ⟨frontPc, front, G, pc, u, pref, here, built, steps, op.staticcall,
    c, s, o, x, y, ⟨spawn, recipient⟩, rest⟩

/-- A different packet cannot be substituted even by supplying a fresh child run
with the same code and world. The spawn and entry fix the child context. -/
#tooth tooth_pcs_packet_substitution :
    ∀ {ctx c : CallContext} {u s : Frame.State} {packet : Bytes} {w : World} {code : ByteArray},
      P3AirInvoke.Spawned ctx u c s → c.calldata ≠ packet → ¬ PacketAcceptedVia packet w code (P3AirInvoke.Spawned ctx u) := by
  rintro ctx c u s packet w code ⟨a, p, stepA, enterA⟩ neq
    ⟨d, t, _, _, _, ⟨b, q, stepB, enterB⟩, data, _⟩
  rw [stepA] at stepB
  cases stepB
  rw [enterA] at enterB
  cases enterB
  exact neq data

/-- Recover the verifier front and its exact child invocation from the terminal
observation of the compiled program. -/
theorem front_of_finished {code pcsCode : ByteArray}
    (hComp : keccakSlabVerifierJ128.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hEmpty : s.machine.stack = [])
    (hl : ctx.calldata.length < 2 ^ 128)
    (hsel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (hpcs : PcsDeployed ctx s.world pcsCode)
    (hRun : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Bound ctx.calldata ∧ slot ctx s.world slotPcs ≠ 0 ∧ FrontAccepted ctx s pcsCode ∧
      o = abi [1] ∧ t.world = s.world := by
  have hObs := keccakSlabVerifierJ128_refines code hComp ctx hCode s hEmpty
  have hMain := main_verifyReceipt_sound hl hsel hpcs (mb s.machine.memory) s s ⟨⟨rfl, rfl, by rw [hEmpty]; rfl⟩, rfl⟩
  have hEval : FinOut (fun o' w' => Bound ctx.calldata ∧ slot ctx s.world slotPcs ≠ 0 ∧
      FrontAccepted ctx s pcsCode ∧ o' = abi [1] ∧ w' = s.world) (keccakSlabVerifierJ128.eval ctx s) := by
    unfold EvmProg.eval
    cases hSt : evalStmt keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size keccakSlabVerifierJ128.main 0 s with
    | halt res => rw [hSt] at hMain; exact hMain
    | cont s' => rw [hSt] at hMain; exact hMain.elim
  have hRes := finOut_obs _ _ hObs hEval
  rw [hRun] at hRes
  exact hRes

/-- **Jaune acceptance soundness of compiled `KeccakSlabVerifierJ128` + `KeccakSlabPcs`**:
for any Jaune `Frame.run` of the compiled `keccakSlabVerifierJ128` bytecode on `verifyReceipt`
that finishes normally with `(o, t)` under `PcsDeployed`:
1. The envelope is bound to `(vkDigest, statementsRoot)` (`Bound ctx.calldata`),
2. `slotPcs` is initialized (`slot ctx s.world slotPcs ≠ 0`),
3. The `STATICCALL` into compiled `KeccakSlabPcs` finished, satisfied `keccakSlabPcsProg.eval`,
   returned a reply beginning with `word 1`, and preserved `s.world`, and
4. `verifyReceipt` returned `abi [1]` and preserved `s.world`. -/
theorem keccakSlabVerifierJ128_accepts_sound {code pcsCode : ByteArray}
    (hComp : keccakSlabVerifierJ128.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code)
    {s t : Frame.State} {o : Bytes} (hEmpty : s.machine.stack = [])
    (hl : ctx.calldata.length < 2 ^ 128)
    (hsel : selector ctx.calldata = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)
    (hpcs : PcsDeployed ctx s.world pcsCode)
    (hRun : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Bound ctx.calldata ∧ slot ctx s.world slotPcs ≠ 0 ∧ PcsAccepted ctx s pcsCode ∧
      o = abi [1] ∧ t.world = s.world := by
  have hRes := front_of_finished hComp hCode hEmpty hl hsel hpcs hRun
  obtain ⟨b, nz, pcs, out, hw⟩ := hRes
  exact ⟨b, nz, pcs.compiled hComp hCode hEmpty, out, hw⟩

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

/-- Open the gate's successful `STATICCALL` down to the actual instruction, its reply,
the initiated verifier frame, the front's packet and the PCS frame. -/
def VerifiedCall (p : Params) (ctx : CallContext) (w : World) (input : Bytes) (pcsCode : ByteArray) : Prop :=
  ∃ (s t : Frame.State) (g : U256) (rest : List U256) (c : CallContext) (u v : Frame.State),
    s.world = w ∧
    s.machine.stack = g :: Nat.toU256 p.verifier :: Nat.toU256 0x1000 :: Nat.toU256 input.length ::
      Nat.toU256 0xc00 :: Nat.toU256 32 :: rest ∧
    rd (mb s.machine.memory) 0x1000 input.length = input ∧
    runNextOpJaune ctx s (.message .staticcall) = .cont t ∧ t.machine.stack = 1 :: rest ∧
    t.machine.returnData = abi [1] ∧ t.world = w ∧
    32 ≤ (Nat.toU256 t.machine.returnData.length).toNat ∧
    [1] = (List.range 1).map (fun i => val (mb t.machine.memory) (0xc00 + 32 * i)) ∧
    P3AirInvoke.Spawned ctx s c u ∧ c.calldata = input ∧ c.recipient = (Nat.toU256 p.verifier).toAddress ∧
    c.block = ctx.block ∧ keccakSlabVerifierJ128.compile = .ok c.code ∧ u.machine.stack = [] ∧
    u.world = w ∧ Frame.run ⟨0, c, u⟩ = .ok (.finished (abi [1]) v) ∧ v.world = w ∧
    PcsDeployed c w pcsCode ∧ slot c w slotPcs ≠ 0 ∧ PcsAccepted c u pcsCode

/-- Reconstruct the gate's successful call from exactly the two parent states that
are linked to the verifier child. -/
theorem VerifiedCall.ran {p : Params} {ctx : CallContext} {w : World} {input : Bytes}
    {pcsCode : ByteArray} (call : VerifiedCall p ctx w input pcsCode) :
    Ran ctx true w w p.verifier 0 input [1] := by
  obtain ⟨s, t, g, rest, _, _, _, hw, stk, inp, run, status, _, same, len, valEq, _⟩ := call
  exact ⟨s, t, g, rest, rest, hw, stk, inp, run, ⟨1, by decide, status⟩, same, len, valEq⟩

/-- The verifier child supplied by the gate instruction has the gate's arguments,
and its own PCS call is reached from that same child. -/
private theorem verify_child {p : Params} {ctx : CallContext} {w w' : World} {input : Bytes}
    (hd : SlabDeployed p ctx w) (h : Ran ctx true w w' p.verifier 0 input [1])
    (hl : input.length < 2 ^ 65)
    (hsel : selector input = (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat) :
    Bound input ∧ ∃ pcsCode, keccakSlabPcsProg.compile = .ok pcsCode ∧
      VerifiedCall p ctx w input pcsCode := by
  obtain ⟨code, hComp, hc, hdel, hpre⟩ := hd.slab
  obtain ⟨pcsCode, hPcsComp, hPcsDep⟩ := hd.pcs
  obtain ⟨s, t, g, rest, rest', hw, hst, hin, hrun, ⟨f, hf, hft⟩, _, hrd, hval⟩ := h
  simp only [ite_true, List.nil_append] at hrun hst
  have plain : getDelegatedCodeAddress (s.code (Nat.toU256 p.verifier).toAddress) = none := by
    show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
    rw [hw, hc]; exact hdel
  rcases P3AirInvoke.run_cases_from hd.stateGas hst plain hpre hrun with fail | ok
  · rw [hft] at fail
    injection fail with e _
    exact absurd e hf
  obtain ⟨c, u, o, v, spawn, cd, codeEq, stack, world, run, status, _, final, reply, addr, blockEq, _⟩ := ok
  have inputEq : c.calldata = input := by
    rw [cd, U256.toNat_toU256_of_lt (by decide), U256.toNat_toU256_of_lt (by omega), hin]
  have ccode : c.code = code := by
    rw [codeEq]
    show (Jaune.State.get s.world.state _).code = _
    rw [hw, hc]
  have worldEq := world.trans hw
  have dep := hPcsDep c addr blockEq
  obtain ⟨b, nz, pcs, out, same⟩ := keccakSlabVerifierJ128_accepts_sound hComp ccode stack
    (by rw [inputEq]; omega) (by rw [inputEq]; exact hsel) (by rw [worldEq]; exact dep) run
  rw [inputEq] at b
  rw [worldEq] at nz same
  rw [out] at reply run
  exact ⟨b, pcsCode, hPcsComp, s, t, g, rest, c, u, v, hw, hst, hin, hrun, status,
    reply, final.trans same, hrd, hval, spawn, inputEq, addr, blockEq, ccode.symm ▸ hComp, stack, worldEq,
    run, same, dep, nz, pcs⟩

/-- **From `WhirOrderGate.AcceptedBy` to `Carries` and the linked verifier calls**:
when `WhirOrderGate` is deployed over compiled `KeccakSlabVerifierJ128` + `KeccakSlabPcs`,
an envelope that it accepted carries `p.vk` and `WhirOrderGate.statementsRoot p seq root anchor`, and
executed compiled `keccakSlabPcsProg` with a reply beginning with `word 1`. -/
theorem accepted_j128_sound {p : Params} {ctx : CallContext} {w : World} {seq root anchor : Nat} {env : Bytes}
    (hd : SlabDeployed p ctx w) (hAcc : WhirOrderGate.AcceptedBy p ctx w seq root anchor env) :
    ∃ pcsCode : ByteArray,
      keccakSlabPcsProg.compile = .ok pcsCode ∧
      Carries env p.vk (WhirOrderGate.statementsRoot p seq root anchor) ∧
      VerifiedCall p ctx w (callInput Erc8551.Sel.verifyReceipt [p.vk, WhirOrderGate.statementsRoot p seq root anchor, 96, env.length] env) pcsCode := by
  obtain ⟨hseq, hroot, hanc, hsmall, w', hran⟩ := hAcc
  have hvk : p.vk < 2 ^ 256 := p.small.2.1
  have hsr : WhirOrderGate.statementsRoot p seq root anchor < 2 ^ 256 := keccak_lt _
  obtain ⟨i0, i1, i2, i3, i4⟩ := input_words hvk hsr env (by omega)
  have hlen : (callInput Erc8551.Sel.verifyReceipt [p.vk, WhirOrderGate.statementsRoot p seq root anchor, 96, env.length] env).length < 2 ^ 65 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨b, pcsCode, hPcsComp, hPcsAcc⟩ := verify_child hd hran hlen (i0.trans (by decide +kernel))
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
      VerifiedCall p ctx w (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg seq root anchor, 96, env.length] env) pcsCode ∧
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
def Shown (cfg : RecordsConfig) (p : Params) (ctx : CallContext) (w : World) (env : Bytes) (seq root anchor : Nat) : Prop :=
  seq < 2 ^ 64 ∧ root < 2 ^ 256 ∧ anchor < 2 ^ 256 ∧
  ∃ pcsCode : ByteArray,
    keccakSlabPcsProg.compile = .ok pcsCode ∧
    Carries env (vkDigest cfg) (recordsStatementsRoot cfg seq root anchor) ∧
    VerifiedCall p ctx w (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg seq root anchor, 96, env.length] env) pcsCode ∧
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
  Pinned cfg p ∧ SlabDeployed p x.1 x.2 ∧
  Shown cfg p x.1 x.2 (WhirOrderGate.proofOf x.1) (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68)

/-- `root` is the root in one of these calls, whose proof showed it under an on-chain registered anchor. -/
def ShownIn (cfg : RecordsConfig) (p : Params) (log : List Sent) (root : Nat) : Prop :=
  ∃ x ∈ log, OrderEscrow.at_ x.1 4 = root ∧ AnchorRegistered p log (OrderEscrow.at_ x.1 68) ∧ ShownBy cfg p x

theorem shown_of_accepted {cfg : RecordsConfig} {p : Params} {ctx : CallContext} {w : World}
    {seq root anchor : Nat} {env : Bytes}
    (hd : SlabDeployed p ctx w) (pin : Pinned cfg p)
    (hAcc : WhirOrderGate.AcceptedBy p ctx w seq root anchor env) : Shown cfg p ctx w env seq root anchor :=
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
  | admitted _ _ _ _ _ _ _ _ _ _ sent => exact ⟨sent, pin, hd, shown_of_accepted hd pin sent⟩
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
        a, pin, there, shown_of_accepted there pin a⟩).congr here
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
  pinned : Pinned cfg p
  deployed : SlabDeployed p x.1 x.2
  bounds : OrderEscrow.at_ x.1 36 < 2 ^ 64 ∧ OrderEscrow.at_ x.1 4 < 2 ^ 256 ∧
    OrderEscrow.at_ x.1 68 < 2 ^ 256 ∧ (WhirOrderGate.proofOf x.1).length < 2 ^ 64
  opening : ∃ pcsCode : ByteArray, keccakSlabPcsProg.compile = .ok pcsCode ∧
    VerifiedCall p x.1 x.2 (callInput Erc8551.Sel.verifyReceipt [vkDigest cfg, recordsStatementsRoot cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68), 96,
      (WhirOrderGate.proofOf x.1).length] (WhirOrderGate.proofOf x.1)) pcsCode
  key : envKey (WhirOrderGate.proofOf x.1) = recordsVkPayload cfg
  block : envBlock (WhirOrderGate.proofOf x.1) = blockBytes (recordsPublicPairs cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)

/-- Gate acceptance follows from the very call that supplies the opening. -/
theorem Opened.accepted {cfg : RecordsConfig} {p : Params} {x : Sent} (h : Opened cfg p x) :
    WhirOrderGate.AcceptedBy p x.1 x.2 (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4)
      (OrderEscrow.at_ x.1 68) (WhirOrderGate.proofOf x.1) := by
  obtain ⟨seq, root, anc, len⟩ := h.bounds
  obtain ⟨_, _, call⟩ := h.opening
  refine ⟨seq, root, anc, len, x.2, ?_⟩
  rw [h.pinned.key, ← recordsStatementsRoot_eq_gate h.pinned.program h.pinned.genesis]
  exact call.ran

/-- A matching envelope and block alone cannot authorize a different configured key. -/
#tooth tooth_opened_wrong_key :
    ∀ {cfg : RecordsConfig} {p : Params} {x : Sent},
      p.vk ≠ vkDigest cfg → ¬ Opened cfg p x := by
  intro _ _ _ changed h
  exact changed h.pinned.key

/-- Even with the same envelope, setting the PCS slot at the configured verifier
to zero rules out any linked opening. -/
#tooth tooth_opened_uninitialized :
    ∀ {cfg : RecordsConfig} {p : Params} {x : Sent} {v : CallContext},
      v.recipient = (Nat.toU256 p.verifier).toAddress → slot v x.2 slotPcs = 0 → ¬ Opened cfg p x := by
  intro cfg p x v addr changed h
  obtain ⟨_, _, call⟩ := h.opening
  obtain ⟨_, _, _, _, c, _, _, _, _, _, _, _, _, _, _, _, _, _, toV, _, _, _, _, _, _, _, nz, _⟩ := call
  exact nz ((WhirOrderGate.slot_congr (toV.trans addr.symm) _ _).trans changed)

/-- A proof that was taken with nothing behind it: no trace of the circuit has these public words. -/
def FalseProof (cfg : RecordsConfig) (p : Params) (x : Sent) : Prop := Opened cfg p x ∧ ¬ BackedBy cfg x

/-- The proof system is sound on these calls. -/
def ExtractsOn (cfg : RecordsConfig) (p : Params) (log : List Sent) : Prop := ∀ x ∈ log, Opened cfg p x → BackedBy cfg x

/-- A showing with no collision in its envelope is an opening of the circuit's own statement. -/
theorem ShownBy.opened {cfg : RecordsConfig} {p : Params} {x : Sent} (h : ShownBy cfg p x) :
    Collision (WhirOrderGate.proofOf x.1) (recordsVkPayload cfg)
      (blockBytes (recordsPublicPairs cfg (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)) ∨
      Opened cfg p x := by
  obtain ⟨acc, pin, dep, _, _, _, code, comp, _, pcs, col | ⟨key, block, _⟩⟩ := h
  · exact .inl col
  · exact .inr ⟨pin, dep, ⟨acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1⟩, ⟨code, comp, pcs⟩, key, block⟩

/-- **A settled order's record is under an anchored batch, or one of the calls shows why not.**
When every anchor registered on-chain by `p.anchorAuthority` corresponds to an authentic batch in
`batches` (an arbitrary list of batches with 64-bit sequence numbers), a settled order's record climbs to a batch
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
  · obtain ⟨_, _, _, hseq, hroot, hancLt, _, _, _, _, col | ⟨_, _, ok⟩⟩ := shown
    · exact .inr (.inl col)
    · obtain ⟨bh, hlt, -, heq⟩ := (ok backed).anchored
      rcases records_member_or_second_opening hAnc hseq hroot hlt hreg heq with mem | second
      · exact .inl mem
      · exact .inr (.inr (.inl ⟨bh, hlt, second⟩))
  · exact .inr (.inr (.inr ⟨opened, backed⟩))

/-- **A settled order's record is under an anchored batch**, when the proof system is sound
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

/-- Check a supplied bank hash for each logged call carrying this key and its
matching public block. The trace solver checks every row and the public output. -/
def checkRecordsLog (cfg : RecordsConfig) (bankHash : Nat → Nat → Nat → Nat) (log : List Sent) : Bool :=
  let calls := log.filter fun x =>
    envKey (WhirOrderGate.proofOf x.1) == recordsVkPayload cfg &&
    envBlock (WhirOrderGate.proofOf x.1) == blockBytes (recordsPublicPairs cfg
      (OrderEscrow.at_ x.1 36) (OrderEscrow.at_ x.1 4) (OrderEscrow.at_ x.1 68) 1#64)
  calls.all fun x =>
    let seq := OrderEscrow.at_ x.1 36
    let root := OrderEscrow.at_ x.1 4
    let anc := OrderEscrow.at_ x.1 68
    traceCheck cfg (recordsWitnessInputs cfg seq root anc (bankHash seq root anc)) 1#64

/-- Independently checked records traces discharge extraction on this log.
Every opening passes the filter by its own key and public block equalities. -/
theorem extractsOn_of_checkRecordsLog {cfg : RecordsConfig} {p : Params} {log : List Sent}
    {bankHash : Nat → Nat → Nat → Nat} (h : checkRecordsLog cfg bankHash log = true) :
    ExtractsOn cfg p log := by
  intro x hx opened
  unfold checkRecordsLog at h
  have run := List.all_eq_true.mp h x (List.mem_filter.mpr
    ⟨hx, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr opened.key, beq_iff_eq.mpr opened.block⟩⟩)
  exact backed_of_traceCheck run

/-- Check the registrations in the same log as the admissions. The receiver
supplies the batches it follows. Compute their digests once, under this key. -/
def checkRegistrations (cfg : RecordsConfig) (p : Params)
    (batches : List AnchoredBatch) (log : List Sent) : Bool :=
  let anchors := batches.map fun b =>
    SolanaRecordsWprg.batchAnchorDigest cfg.program cfg.genesis b.seq b.root b.bankHash
  log.all fun x =>
    let a := OrderEscrow.at_ x.1 4
    if WhirOrderGate.selOf x.1 = WhirOrderGate.Sel.setAnchor ∧
        x.1.caller.toU256.toNat = p.anchorAuthority ∧ a ≠ 0 then
      anchors.contains a
    else true

theorem registrations_iff {cfg : RecordsConfig} {p : Params}
    {batches : List AnchoredBatch} {log : List Sent} :
    checkRegistrations cfg p batches log = true ↔ AnchorsBackedBy cfg (AnchorRegistered p log) batches := by
  unfold checkRegistrations
  rw [List.all_eq_true]
  constructor
  · rintro ok a ⟨nz, x, hx, sel, caller, rfl⟩
    have hit := ok x hx
    rw [ite_eq_left ⟨sel, caller, nz⟩, List.contains_iff_mem, List.mem_map] at hit
    obtain ⟨b, hb, e⟩ := hit
    exact ⟨b, hb, e.symm⟩
  · intro anchored x hx
    dsimp only
    split
    · next h =>
      obtain ⟨b, hb, e⟩ := anchored _ ⟨h.2.2, x, hx, h.1, h.2.1, rfl⟩
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨b, hb, e.symm⟩)
    · rfl

/-- A real registration in a one-call log passes for its batch and fails
with that batch omitted. -/
theorem registration_required {cfg : RecordsConfig} {p : Params} {x : Sent}
    (b : AnchoredBatch) (sel : WhirOrderGate.selOf x.1 = WhirOrderGate.Sel.setAnchor)
    (caller : x.1.caller.toU256.toNat = p.anchorAuthority) (nz : OrderEscrow.at_ x.1 4 ≠ 0)
    (digest : OrderEscrow.at_ x.1 4 =
      SolanaRecordsWprg.batchAnchorDigest cfg.program cfg.genesis b.seq b.root b.bankHash) :
    checkRegistrations cfg p [b] [x] = true ∧ checkRegistrations cfg p [] [x] = false := by
  simp [checkRegistrations, sel, caller, nz, ← digest]

/-- With both checks on the gate's own history, a settled leaf has a
path to a followed batch unless the envelope or anchor gives the named
hash exception. This route needs the bank hashes to replay the traces. -/
theorem settled_of_checked_log {cfg : RecordsConfig} {p : Params}
    {batches : List AnchoredBatch}
    {pe : OrderEscrow.Params} {ctx cG : CallContext} {w0 w w' : World} {log : List Sent} (pin : Pinned cfg p)
    (reg : checkRegistrations cfg p batches log = true)
    (hNew : ∀ k, slot cG w0 k = 0)
    (hReach : ReachedOver p cG w0 log w)
    (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1)
    (d : Deployed p ctx w pe.gate)
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress)
    {bankHash : Nat → Nat → Nat → Nat} (traces : checkRecordsLog cfg bankHash log = true) :
    ∃ x ∈ log, let seq := OrderEscrow.at_ x.1 36; let root := OrderEscrow.at_ x.1 4; let anc := OrderEscrow.at_ x.1 68
      AnchorRegistered p log anc ∧
      (∃ index sibs, List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = root) ∧
      ((∃ b ∈ batches, b.seq = seq ∧ b.root = root) ∨
       Collision (WhirOrderGate.proofOf x.1) (recordsVkPayload cfg) (blockBytes (recordsPublicPairs cfg seq root anc 1#64)) ∨
       ∃ bankHash, bankHash < 2 ^ 256 ∧ SecondOpening cfg batches seq root bankHash) :=
  whirOrderGate_j128_settled_anchored pin (registrations_iff.mp reg) hNew hReach o was d hG
    (extractsOn_of_checkRecordsLog traces)

open SolanaRecordsWprg in
/-- Exercise both log checks on the records circuit's sample. The admission
contains the key and public block read by the filter. A different bank
hash must therefore fail the trace check. This tests replay, not a PCS run. -/
private def logExample : Bool :=
  let cfg := sampleConfig
  let b : AnchoredBatch := ⟨1, sampleHonestRoot, sampleHonestBank, by decide⟩
  let a := sampleAnchor b.seq b.root b.bankHash
  let p : Params := ⟨1, vkDigest sampleConfig, 0x3333, 0x4444, 2, 3,
    by exact ⟨by decide, vkDigest_lt _, by decide, by decide, by decide, by decide⟩⟩
  let key := recordsVkPayload cfg
  let block := blockBytes (recordsPublicPairs cfg b.seq b.root a 1#64)
  let packet := (word key.length).drop 28 ++ key ++ List.replicate 10 0 ++
    [block.length.toUInt8, (block.length / 256).toUInt8] ++ List.replicate 32 0 ++ block
  let sent : Nat → Bytes → Sent := fun caller data =>
    ({ (default : CallContext) with caller := caller.toU256.toAddress, calldata := data },
      { state := ∅, transientStorage := ∅ })
  let register := sent 2 ((word WhirOrderGate.Sel.setAnchor).drop 28 ++ abi [a, b.seq, b.root, b.bankHash])
  let admit := sent 3 ((word WhirOrderGate.Sel.admitBatch).drop 28 ++
    abi [b.root, b.seq, a, 128, packet.length] ++ packet)
  let log := [admit, register]
  checkRegistrations cfg p [b] log && !checkRegistrations cfg p [] log &&
    checkRecordsLog cfg (fun _ _ _ => b.bankHash) log &&
    !checkRecordsLog cfg (fun _ _ _ => b.bankHash ^^^ 1) log

#guard logExample

#assert_std_axioms
  noFinish_sound frontRun_stack keccakSlabPcs_world frontRun_line
  visit_seq visit_if located_branch verify_child
  Visit.compiled FrontAccepted.compiled front_of_finished tooth_pcs_packet_substitution
  pcsCallData_run ret_word_one callPcs_sound callPcs_uninit_reverts returnOne_sound
  keccakSlabVerifierJ128_accepts_sound keccakSlabVerifierJ128_uninitialized_reverts
  keccakSlabVerifierJ128_constraints_sound
  accepted_j128_sound accepted_j128_records_ok shown_of_accepted
  whirOrderGate_j128_outcome whirOrderGate_j128_anchors_reached
  whirOrderGate_j128_grounded_reached whirOrderGate_j128_settled_grounded
  VerifiedCall.ran Opened.accepted tooth_opened_wrong_key tooth_opened_uninitialized
  ShownBy.opened whirOrderGate_j128_settled_anchored_or_false whirOrderGate_j128_settled_anchored backed_of_traceCheck
  extractsOn_of_checkRecordsLog registrations_iff registration_required settled_of_checked_log

/-! ## The two-transaction deployment

A staged opening names the exact bytes of a PCS invocation. Only a successful run of the
front can write a marker. The history below starts with no markers and allows other calls
that leave the verifier's storage alone. No assumption about all Keccak inputs is needed.
A different preimage for a marker is exhibited as a collision on the two actual calls. -/

namespace Crank
open Dreggference.Evm.KeccakSlab.Binding (ev_cdl ev_size ev_gt ev_hash wordAt_lt bit_ne range_length val_far
  parseAt_sound BoundAt rd_head)
open Dreggference.Evm.WhirOrderGate (slot_congr)
open Dreggference.Evm.OrderEscrow (at_)

/-- The marker binds the front's own header separately from the caller's digest.
The gate must supply both that header and a preimage of the digest. -/
def marker (vk root : Nat) (packet : Bytes) : Nat :=
  keccakNat (abi [vk, root, keccakNat packet] ++ packet.take packetHeadBytes)

def stageInput (cd header : Bytes) : Bytes :=
  abi [wordAt' cd 4, wordAt' cd 36, wordAt' cd 100] ++ header

def stagedKey (cd header : Bytes) := keccakNat (stageInput cd header)

def packetOf (cd : Bytes) : Bytes := range cd 132 (wordAt' cd 100)

def tagged (cd : Bytes) : Prop := wordAt' cd 132 / 2 ^ 224 = (abiSelector32 openingSig).toNat

/-- A completed front bound its key and public block, consumed exactly its prefix
and constructed this PCS header from the resulting memory. -/
def Prepared (ctx : CallContext) (w : World) (header : Bytes) : Prop :=
  BoundAt 128 ctx.calldata ∧ ∃ (s t : Frame.State) (G : Nat → UInt8),
    s.world = w ∧ s.machine.stack = [] ∧
    evalStmt stagedJ128.fns ctx stagedJ128.fns.size
      (seqList [parseEnvelopeAt 128, bindEnvelope, frontRun]) 0 s = .cont t ∧
    val (mb t.machine.memory) rCUR = val (mb t.machine.memory) rPLEN ∧
    prun ctx.calldata stageHeader (mb t.machine.memory, []) = some (G, []) ∧
    header = rd G mFrontBig packetHeadBytes

def key (cd packet : Bytes) := marker (wordAt' cd 4) (wordAt' cd 36) packet

/-- Either the front installed one marker, or storage is unchanged. A staged
verification additionally requires a marker and a positive answer from the PCS bytes. -/
def Result (ctx : CallContext) (w : World) (pcsCode : ByteArray) (o : Bytes) (w' : World) : Prop :=
  (selector ctx.calldata = (abiSelector32 stageSig).toNat ∧
    ∃ header, Prepared ctx w header ∧ stagedKey ctx.calldata header ≠ 0 ∧
      w' = Wp.write ctx w (stagedKey ctx.calldata header) 1) ∨
  (w' = w ∧ (selector ctx.calldata = Erc8551.Sel.verifyReceipt →
    o = abi [1] ∧
    (tagged ctx.calldata → key ctx.calldata (packetOf ctx.calldata) ≠ 0 ∧
      slot ctx w (key ctx.calldata (packetOf ctx.calldata)) ≠ 0 ∧
      PacketAccepted (packetOf ctx.calldata) w pcsCode) ∧
    (¬ tagged ctx.calldata → Bound ctx.calldata ∧ ∃ t : Frame.State, t.world = w ∧
      CalledPcs stagedJ128.fns ctx stagedJ128.fns.size 0 t (mb t.machine.memory) w pcsCode)))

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

def pairMem (F : Nat → UInt8) (cd : Bytes) :=
  Wp.put F (mFrontBig - 96) [wordAt' cd 4, wordAt' cd 36]

/-- The two paths differ only in the source of the digest. The three stores
strictly precede the call and leave every byte of it intact. -/
theorem bindPacket_sound {digest : EvmStmt} {d : Nat}
    (hd : Ev ctx.calldata (pairMem F ctx.calldata) digest d) :
    let k := keccakNat (abi [wordAt' ctx.calldata 4, wordAt' ctx.calldata 36, d] ++
      rd F mFrontBig packetHeadBytes)
    Checks ctx w F (fun t => ∃ G, Line w G [] t ∧
      rd G mFrontBig (val G rKt) = rd F mFrontBig (val F rKt) ∧
      Ev ctx.calldata G stageKey k ∧ k ≠ 0) P (bindPacket digest) := by
  unfold bindPacket
  simp only [seqList]
  refine hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (store (by decide) (ev_cdl (ev_push (by decide))) [])) ?_
  refine hoare_seq (prun_sound finOut_halt _ (store (by decide) hd [])) ?_
  let b := mFrontBig - 96
  let l := [wordAt' ctx.calldata 4, wordAt' ctx.calldata 36, d]
  let G := Wp.put F b l
  have same : ∀ n, rd G mFrontBig n = rd F mFrontBig n :=
    fun _ => rd_congr fun k hk _ => Wp.put_apart l F b (.inr hk)
  have data : rd G mFrontBig (val G rKt) = rd F mFrontBig (val F rKt) := by
    rw [same, show val G rKt = val F rKt from Wp.val_put F l (by decide)]
  have bytes : rd G b (96 + packetHeadBytes) = abi l ++ rd F mFrontBig packetHeadBytes := by
    rw [rd_split, show rd G b 96 = abi l from Wp.rd_put l F b, show b + 96 = mFrontBig from rfl, same]
  have hk := ev_hash (cd := ctx.calldata) (F := G) (ev_push (show b < 2 ^ 256 by decide))
    (ev_push (show 96 + packetHeadBytes < 2 ^ 256 by decide))
  rw [bytes] at hk
  exact hoare_weaken (fun _ h => h) (fun _ ⟨nz, h⟩ => ⟨G, h, data, hk, nz⟩) (fun _ h => h) (check hk)

theorem bindOpening_sound (size : packetHeadBytes ≤ val F rKt) :
    let msg := rd F mFrontBig (val F rKt)
    Checks ctx w F (fun t => ∃ G, Line w G [] t ∧
      rd G mFrontBig (val G rKt) = msg ∧
      Ev ctx.calldata G stageKey (key ctx.calldata msg) ∧ key ctx.calldata msg ≠ 0)
      P (bindPacket (eKeccakMem (pushNat mFrontBig) (ld rKt))) := by
  let l := [wordAt' ctx.calldata 4, wordAt' ctx.calldata 36]
  let G := pairMem F ctx.calldata
  have len : val G rKt = val F rKt := Wp.val_put F l (by decide)
  have data : rd G mFrontBig (val F rKt) = rd F mFrontBig (val F rKt) :=
    rd_congr fun k hk _ => Wp.put_apart l F (mFrontBig - 96) (.inr (by
      exact Nat.le_trans (show mFrontBig - 96 + 32 * 2 ≤ mFrontBig by decide) hk))
  have h := ev_hash (cd := ctx.calldata) (ev_push (show mFrontBig < 2 ^ 256 by decide))
    (ev_ld (by decide) len)
  rw [data] at h
  have b := bindPacket_sound (ctx := ctx) (F := F) (w := w) (P := P) h
  rw [rd_head F mFrontBig packetHeadBytes _ size] at b
  exact b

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
theorem checkedFront (head : Nat) (hh : head ≤ 128) (hl : ctx.calldata.length < 2 ^ 128) :
    Checks ctx w F (fun t => BoundAt head ctx.calldata ∧ Line w (mb t.machine.memory) [] t ∧
      ∃ s : Frame.State, s.world = w ∧ s.machine.stack = [] ∧
        evalStmt stagedJ128.fns ctx stagedJ128.fns.size (seqList [parseEnvelopeAt head, bindEnvelope, frontRun]) 0 s = .cont t)
      P (seqList [parseEnvelopeAt head, bindEnvelope, frontRun]) := by
  have h : Checks ctx w F (fun t => BoundAt head ctx.calldata ∧ ∃ G, Line w G [] t)
      P (seqList [parseEnvelopeAt head, bindEnvelope, frontRun]) := by
    simp only [seqList]
    refine hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (parseAt_sound head hh verifierJ128_reject_at verifierJ128_reject_lt hl F)) fun s ⟨_, hp, hs⟩ => ?_
    refine (hoare_seq (hoare_weaken (fun _ h => h) (fun _ h => h) (fun _ h => fin_false_to_finOut h)
      (bind_sound verifierJ128_reject_at verifierJ128_reject_lt hp)) fun t ⟨b, G, ht⟩ => ?_) s hs
    exact hoare_weaken (fun _ h => h) (fun _ h => ⟨b, h⟩) (fun _ h => h) frontRun_line t ht
  intro s hs
  have hh := h s hs
  cases he : evalStmt keccakSlabVerifierJ128.fns ctx keccakSlabVerifierJ128.fns.size
      (seqList [parseEnvelopeAt head, bindEnvelope, frontRun]) 0 s with
  | halt o => rw [he] at hh; exact hh
  | cont t =>
    rw [he] at hh
    obtain ⟨b, _, ht⟩ := hh
    exact ⟨b, ⟨ht.1, rfl, ht.2.2⟩, s, hs.1, List.map_eq_nil_iff.mp hs.2.2, he⟩

theorem stageHeader_run (cd : Bytes) (F : Nat → UInt8) :
    ∃ G, prun cd stageHeader (F, []) = some (G, []) := by
  have pw : ∀ x : Word, pushWord x = pushNat x.toNat := fun x => by
    unfold pushNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold stageHeader stateAt
  simp only [seqList, pw]
  apply Exists.intro
  refine prun_seq (store (by decide) (ev_push (BitVec.isLt _)) []) ?_
  refine prun_seq (prun_seq (mcopy_run (ev_push (by decide)) (ev_push (by decide)) (ev_push (by decide)) [])
    (prun_seq (store (by decide) (ev_ld (by decide) rfl) [])
      (prun_seq (store (by decide) (ev_ld (by decide) rfl) []) (store (by decide) (ev_ld (by decide) rfl) [])))) ?_
  refine prun_seq (store (by decide) (ev_push (by decide)) []) ?_
  exact store (by decide) (ev_push (by decide)) []

theorem stageFront_sound (hl : ctx.calldata.length < 2 ^ 128)
    (sel : selector ctx.calldata = (abiSelector32 stageSig).toNat) :
    Checks ctx w F (fun _ => False) (Result ctx w pc) stageFront := by
  unfold stageFront
  simp only [seqList]
  refine hoare_seq (need_sload_pcs verifierJ128_reject_at verifierJ128_reject_lt) fun s ⟨_, hs⟩ => ?_
  refine (hoare_seq (checkedFront 128 (by decide) hl) fun t ⟨hb, ht, s₀, hw, st, run⟩ => ?_) s hs
  refine (hoare_seq (check (ev_eq (ev_ld (by decide) rfl) (ev_ld (by decide) rfl)))
    fun u ⟨cursor, hu⟩ => ?_) t ht
  obtain ⟨G, hG⟩ := stageHeader_run ctx.calldata (mb t.machine.memory)
  refine (hoare_seq (prun_sound finOut_halt _ hG) ?_) u hu
  refine hoare_seq (bindPacket_sound (ev_cdl (ev_push (by decide)))) fun u ⟨H, hu, _, hk, nz⟩ => ?_
  have prep : Prepared ctx w (rd G mFrontBig packetHeadBytes) :=
    ⟨hb, s₀, t, G, hw, st, run, bit_ne.mp cursor, hG, rfl⟩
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
  refine (hoare_seq (check (ev_isz (ev_lt (ev_ld (by decide) rfl) (ev_push (by decide)))))
    fun s ⟨size, hs⟩ => ?_) s hs
  have fit : packetHeadBytes ≤ val G rKt := by
    by_cases h : val G rKt < packetHeadBytes
    · simp [h] at size
    · omega
  refine (hoare_seq (bindOpening_sound fit) fun t ⟨H, ht, data, hk, nz⟩ => ?_) s hs
  refine (hoare_seq (need_slot hk verifierJ128_reject_at verifierJ128_reject_lt) fun u ⟨stored, hu⟩ => ?_) t ht
  refine (hoare_seq (invokePcs_sound (body := invokePcs) (start := u) verifierJ128_reject_at verifierJ128_reject_lt verifierJ128_fns_noFinish hd init)
    fun v ⟨yes, _, hv⟩ => ?_) u ⟨hu, .root⟩
  rw [data, msg] at yes
  obtain ⟨c, s, out, x, y, _, hrun⟩ := yes
  have yes : PacketAccepted (packetOf ctx.calldata) w pc := ⟨c, s, out, x, y, trivial, hrun⟩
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
    refine hoare_seq (checkedFront 96 (by decide) hl) fun t ⟨b, ht, _⟩ => ?_
    refine (hoare_seq (callPcs_sound verifierJ128_reject_at verifierJ128_reject_lt verifierJ128_fns_noFinish hd t)
      fun s ⟨_, pcs, _, hs⟩ => ?_) t ⟨ht, rfl⟩
    exact returnOne_sound (.inr ⟨rfl, fun _ => ⟨rfl, fun h => (plain h).elim, fun _ => ⟨b, t, ht.1, pcs⟩⟩⟩) s hs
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
      ∃ msg, Prepared x.1 x.2 msg ∧ stagedKey x.1.calldata msg = k := by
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
        Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (show stagedKey c.calldata msg < 2 ^ 256 from keccak_lt _)] at stored
      by_cases eq : stagedKey c.calldata msg = k
      · exact ⟨_, List.mem_cons_self, sel, msg, prep, eq⟩
      · rw [ite_eq_right eq, slot_congr (addr.trans here.symm)] at stored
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
    wordAt' x.1.calldata 4 = vk ∧ wordAt' x.1.calldata 36 = sr ∧
    wordAt' x.1.calldata 100 = keccakNat packet ∧ Prepared x.1 x.2 (packet.take packetHeadBytes)

def Clash (log : List Sent) (vk sr : Nat) (packet : Bytes) : Prop :=
  ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
    ∃ msg, Prepared x.1 x.2 msg ∧ stagedKey x.1.calldata msg = marker vk sr packet ∧
      stageInput x.1.calldata msg ≠ abi [vk, sr, keccakNat packet] ++ packet.take packetHeadBytes

theorem marker_cases {log : List Sent} {vk sr : Nat} {packet : Bytes}
    (hv : vk < 2 ^ 256) (hs : sr < 2 ^ 256)
    (prior : ∃ x ∈ log, selector x.1.calldata = (abiSelector32 stageSig).toNat ∧
      ∃ msg, Prepared x.1 x.2 msg ∧ stagedKey x.1.calldata msg = marker vk sr packet) :
    Matches log vk sr packet ∨ Clash log vk sr packet := by
  obtain ⟨x, mem, sel, msg, prep, eq⟩ := prior
  by_cases same : stageInput x.1.calldata msg =
      abi [vk, sr, keccakNat packet] ++ packet.take packetHeadBytes
  · simp only [stageInput, abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at same
    have split : ∀ {a b : Nat} {xs ys : Bytes}, a < 2 ^ 256 → b < 2 ^ 256 →
        word a ++ xs = word b ++ ys → a = b ∧ xs = ys := by
      intro a b xs ys ha hb e
      have head := congrArg (fun l : Bytes => Bytes.toNat (l.take 32)) e
      simp only [List.take_left' (word_length _), toNat_word ha, toNat_word hb] at head
      subst b
      exact ⟨rfl, List.append_cancel_left e⟩
    obtain ⟨v, tail⟩ := split (wordAt_lt _ _) hv same
    obtain ⟨r, rest⟩ := split (wordAt_lt _ _) hs tail
    obtain ⟨d, rfl⟩ := split (wordAt_lt _ _) (keccak_lt _) rest
    exact .inl ⟨x, mem, sel, v, r, d, prep⟩
  · exact .inr ⟨x, mem, sel, msg, prep, eq, same⟩

variable {p : Params} {log : List Sent}

/-- A tagged packet encoded by the gate is read back with its original tag,
length and contents. The key and statements root occupy the preceding words. -/
theorem tagged_input {vk sr : Nat} {packet cd : Bytes}
    (hv : vk < 2 ^ 256) (hs : sr < 2 ^ 256) (hl : packet.length < 2 ^ 256)
    (input : cd = callInput Erc8551.Sel.verifyReceipt [vk, sr, 96, packet.length] packet)
    (tag : wordAt' packet 0 / 2 ^ 224 = (abiSelector32 openingSig).toNat) :
    tagged cd ∧ packetOf cd = packet ∧ selector cd = Erc8551.Sel.verifyReceipt ∧
      wordAt' cd 4 = vk ∧ wordAt' cd 36 = sr := by
  obtain ⟨s0, v, r, n, bytes⟩ := input_words hv hs packet hl
  rw [input]
  refine ⟨?_, ?_, s0, v, r⟩
  · unfold tagged wordAt'
    rw [show (132 : Nat) = 132 + 0 from rfl, bytes 0 32]
    exact tag
  · unfold packetOf
    rw [n, show (132 : Nat) = 132 + 0 from rfl, bytes 0 packet.length]
    simp [range, List.sliceD, List.takeD_eq_take]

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
  obtain ⟨kind, msg, sel, vk, rt⟩ := tagged_input p.small.2.1 srlt (by omega) input tag
  rcases res with ⟨bad, _⟩ | ⟨_, ok⟩
  · exact absurd (sel.symm.trans bad) (by decide +kernel)
  obtain ⟨nz, stored, opened⟩ := (ok sel).2.1 kind
  rw [msg] at nz stored opened
  have k : key c.calldata packet = marker p.vk sr packet := by rw [key, vk, rt]
  rw [k] at stored nz
  exact ⟨pcs.compiled, opened, marker_cases p.small.2.1 srlt (origin hist addr nz (keccak_lt _) stored)⟩

/-- End-to-end admission on the compiled bytes. The sequence, records root and
authorized anchor are read from this gate call. The accepted packet went to the deployed PCS.
Unless the two named marker inputs collide, its digest is the fourth argument of an earlier
front for those values and its header is the one that front computed. -/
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

#assert_std_axioms need_slot need_sload_pcs invokePcs_sound check bindPacket_sound bindOpening_sound loadPacket_sound checkedFront stageHeader_run stageFront_sound finalizePcs_sound dispatch main_sound runtime origin marker_cases tagged_input accepted admit_staged_sound

end Crank

end Dreggference.Evm.KeccakSlab.Sound
