-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SolanaFoldRecords
import Dreggference.Evm.KeccakSlabSound
import Dreggference.Evm.SendRun

/-!
# Permissionless admission of a folded Solana batch

A separate deployment of the order gate. It has no registration method or
anchor storage. The gate calls the pinned records verifier and an immutable
fold receiver on the same batch before writing anything. The two ABI tails
are independent. Only the records envelope goes to J128.

The fold receiver must implement the statement of `SolanaFoldRecords.verify`
and verify the terminal cut under the fixed programs. `ReceiverSound` names
this deployment obligation. The Lean trace replay is an executable reference
for the receiver. This module does not deploy a succinct EVM fold verifier.
-/

namespace Dreggference.Evm.WhirOrderGate.Fold

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.Erc8551.Verifier (blockBytes blockHash rootE blockHash_ev)
open Dreggference.Evm.OrderEscrow (at_)
open Dreggference.Evm.KeccakSlab.Sound (SlabDeployed Pinned Shown shown_of_accepted)
open Dreggference.Evm.SolanaFoldRecords (Evidence Authenticated)
open Dreggference.Evm.SolanaRecordsWprg (RecordsConfig)

set_option autoImplicit false

def admitSel : Nat := 0x8b837c93
def verifySel : Nat := 0xe27ab7a5

#guard admitSel == (abiSelector32 "admitFold(bytes32,uint64,bytes32,bytes,bytes)").toNat
#guard verifySel == (abiSelector32 "verifyFold(bytes32,bytes32,uint64,bytes32,bytes32,bytes)").toNat

/-- The receiver is fixed at code generation. It accepts the program,
genesis, slot, records root, digest and the second proof. -/
abbrev Receiver := Fin (2 ^ 160)

def args (p : Params) : Args :=
  .ofList [.lit p.program, .lit p.genesis, v 2, v 1, v 7, 192, v 9]

def admit (p : Params) (receiver : Receiver) : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (le 228 (.env .cdsize)) 1,
  .require (eq (.cd 100) 160) 1,
  .set 1 (.cd 4),
  .set 2 (.cd 36),
  .require (lt (v 2) (.lit (2 ^ 64))) 2,
  .set 7 (.cd 68),
  .require (lt 0 (v 7)) 7,
  .set 3 (statementE p (v 2) (v 1) (v 7)),
  .set 4 (.cd 164),
  .require (lt (v 4) (.lit (2 ^ 32))) 1,
  .set 8 (.cd 132),
  .require (eq (v 8) (192 + shl (shr (v 4 + 31) 5) 5)) 1,
  .set 9 (.cd (4 + v 8)),
  .require (lt (v 9) (.lit (2 ^ 32))) 1,
  .require (le (36 + v 8 + v 9) (.env .cdsize)) 1,
  .set 5 (blockHash (recordsEntries p (v 3) (v 2) (v 1) (v 7))),
  .call true (.lit p.verifier) Erc8551.Sel.verifyReceipt (.ofList [.lit p.vk, rootE (v 5), 96, v 4])
    (some (196, v 4)) [6] 3,
  .require (eq (v 6) 1) 3,
  .call true (.lit receiver.val) verifySel (args p) (some (36 + v 8, v 9)) [6] 8,
  .require (eq (v 6) 1) 8,
  raise (v 2),
  markRoot (v 1),
  .stop]

def queries : List (Nat × Cmd) :=
  [(Sel.proveLeaf, proveC), (OrderEscrow.Sel.known, knownC),
    (Sel.admitted, admittedC), (Sel.latest, latestC)]

def gate (p : Params) (receiver : Receiver) : Cmd :=
  .seq (.set 0 (shr (.cd 0) 224)) (.ite (eq (v 0) (.lit admitSel))
    (admit p receiver) (dispatch queries))

theorem independent (p : Params) (receiver : Receiver) (a : Nat) (ha : a < 2 ^ 160) :
    gate { p with anchorAuthority := a, small :=
      ⟨p.small.1, p.small.2.1, p.small.2.2.1, p.small.2.2.2.1, ha, p.small.2.2.2.2.2⟩ } receiver = gate p receiver := rfl

def envelope (ctx : CallContext) := cdRange ctx 196 (at_ ctx 164)
def packet (ctx : CallContext) :=
  cdRange ctx ((36 + at_ ctx 132) % 2 ^ 256) (at_ ctx ((4 + at_ ctx 132) % 2 ^ 256))

def foldInput (p : Params) (seq root digest : Nat) (proof : Bytes) : Bytes :=
  callInput verifySel [p.program, p.genesis, seq, root, digest, 192, proof.length] proof

def recordsInput (p : Params) (ctx : CallContext) :=
  callInput Erc8551.Sel.verifyReceipt
    [p.vk, statementsRoot p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68), 96, (envelope ctx).length] (envelope ctx)

/-- The second call runs in the world left by the first static call. -/
def Checked (p : Params) (receiver : Receiver) (ctx : CallContext) (w : World) : Prop :=
  AcceptedBy p ctx w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (envelope ctx) ∧
  ∃ mid last, Ran ctx true w mid p.verifier 0 (recordsInput p ctx) [1] ∧
    Ran ctx true mid last receiver.val 0
    (foldInput p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (packet ctx)) [1]

structure Marked (p : Params) (receiver : Receiver) (ctx : CallContext) (w after : World) : Prop where
  checked : Checked p receiver ctx w
  root : isRoot ctx after (at_ ctx 4)
  high : latest ctx after = max (latest ctx w) (at_ ctx 36)
  leaves : ∀ j, j < 2 ^ 256 → (isLeaf ctx after j ↔ isLeaf ctx w j)
  roots : ∀ j, j < 2 ^ 256 → j ≠ at_ ctx 4 → (isRoot ctx after j ↔ isRoot ctx w j)

variable {p : Params} {receiver : Receiver} {ctx : CallContext}

theorem args_ev (τ : St) : (args p).ev ctx τ =
    [p.program, p.genesis, τ.v 2, τ.v 1, τ.v 7, 192, τ.v 9] := by
  simp only [args, Args.ofList, Args.ev]
  rw [ev_lit p.program τ, Nat.mod_eq_of_lt p.small.2.2.1,
    ev_lit p.genesis τ, Nat.mod_eq_of_lt p.small.2.2.2.1]
  rfl

theorem admit_wp {σ : St} {Q : St → Prop}
    (gas : ctx.block.rules.stateGas = none) (code : σ.w.state.Protected ctx.recipient) :
    wp ctx (fun _ w' => Marked p receiver ctx σ.w w') True (admit p receiver) Q σ := by
  simp only [admit, Cmd.block]
  need h0; need h1; need h2
  refine wp_set fun root hroot => ?_
  obtain rfl : root = at_ ctx 4 := hroot
  refine wp_set fun seq hseq => ?_
  obtain rfl : seq = at_ ctx 36 := hseq
  need h3
  have h3 : at_ ctx 36 < 2 ^ 64 := h3
  refine wp_set fun anc hanc => ?_
  obtain rfl : anc = at_ ctx 68 := hanc
  need hnz
  refine wp_set fun stmt hstmt => ?_
  have hs : stmt = statement p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) := by
    rw [hstmt, statementE_ev]; simp [ev_v, St.set]
  subst hs
  refine wp_set fun len hlen => ?_
  obtain rfl : len = at_ ctx 164 := hlen
  need h5
  refine wp_set fun off hoff => ?_
  obtain rfl : off = at_ ctx 132 := hoff
  need h6
  refine wp_set fun plen hplen => ?_
  obtain rfl : plen = at_ ctx ((4 + at_ ctx 132) % 2 ^ 256) := hplen
  need h7; need h8
  refine wp_set fun bh hbh => ?_
  have hash : bh = keccakNat (blockBytes (recordsPairs p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68))) := by
    rw [hbh]
    exact blockHash_ev (recordsEntries_holds (p := p) (by simp [St.set]) (by simp [St.set])
      (by simp [St.set]) (by simp [St.set]) h3)
      (by simp only [recordsPairs, word4Pairs, List.length_append, List.length_cons, List.length_nil]; decide)
  subst hash
  refine ⟨trivial, fun mid outs hl ran => ?_⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨short, ran⟩ := ran
  have stays := ran.static gas ctx.recipient code
  have pure := StaticWorld.staticPure gas code ran
  have ev : ∀ τ : St, (Exp.lit p.verifier).ev ctx τ = p.verifier :=
    fun _ => Nat.mod_eq_of_lt (Nat.lt_trans p.small.1 (by decide))
  rw [ev, verifyArgs_ev (seq := at_ ctx 36) (root := at_ ctx 4) (anchor := at_ ctx 68)
    (by simp [St.set])] at ran
  simp only [St.sets]
  need yes
  obtain rfl : a = 1 := yes
  have j128 : AcceptedBy p ctx σ.w (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (envelope ctx) :=
    ⟨h3, at_lt 4, at_lt 68, by rw [envelope, cdRange_length]; exact short, mid,
      by rw [envelope, cdRange_length]; exact ran⟩
  refine ⟨trivial, fun last reply size recv => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp size
  obtain ⟨_, recv⟩ := recv
  have still := StaticWorld.staticPure gas stays.1 recv
  have er : ∀ τ : St, (Exp.lit receiver.val).ev ctx τ = receiver.val :=
    fun _ => Nat.mod_eq_of_lt (Nat.lt_trans receiver.isLt (by decide))
  rw [er, args_ev] at recv
  simp only [St.sets]
  need accepted
  obtain rfl : b = 1 := accepted
  have checked : Checked p receiver ctx σ.w :=
    ⟨j128, mid, last, by rw [recordsInput, envelope, cdRange_length]; exact ran,
      by rw [foldInput, packet, cdRange_length]; exact recv⟩
  have st : ∀ j, slot ctx last j = slot ctx σ.w j := fun j => (still j).trans (pure j)
  refine raise_wp (S := at_ ctx 36) rfl h3 fun w1 c1 c2 c3 => ?_
  have c1 : slot ctx w1 0 / 4 = max (slot ctx σ.w 0 / 4) (at_ ctx 36) := by rw [← st 0]; exact c1
  have c2 : slot ctx w1 0 % 4 = slot ctx σ.w 0 % 4 := by rw [← st 0]; exact c2
  have c3 : ∀ j, j < 2 ^ 256 → j ≠ 0 → slot ctx w1 j = slot ctx σ.w j :=
    fun j hj ne => (c3 j hj ne).trans (st j)
  have low : ∀ j, j < 2 ^ 256 → slot ctx w1 j % 4 = slot ctx σ.w j % 4 := by
    intro j hj
    by_cases e : j = 0
    · rw [e]; exact c2
    · rw [c3 j hj e]
  refine markRoot_wp (K := at_ ctx 4) rfl (at_lt 4) fun w2 b1 b2 b3 b4 => ?_
  change slot ctx w2 (at_ ctx 4) % 2 = slot ctx w1 (at_ ctx 4) % 2 at b2
  change slot ctx w2 (at_ ctx 4) / 4 = slot ctx w1 (at_ ctx 4) / 4 at b3
  change ∀ j, j < 2 ^ 256 → j ≠ at_ ctx 4 → slot ctx w2 j = slot ctx w1 j at b4
  change Marked p receiver ctx σ.w w2
  refine ⟨checked, b1, ?_, ?_, ?_⟩
  · unfold latest
    by_cases e : at_ ctx 4 = 0
    · rw [e] at b3; rw [b3, c1]
    · rw [b4 0 (by decide) (Ne.symm e), c1]
  · intro j hj
    have l := low j hj
    unfold isLeaf
    by_cases e : j = at_ ctx 4
    · rw [e] at l ⊢; omega
    · rw [b4 j hj e]; omega
  · intro j hj ne
    have l := low j hj
    unfold isRoot
    rw [b4 j hj ne]; omega

set_option maxRecDepth 16000 in
theorem gate_ok : (gate p receiver).ok = true := rfl

/-- The successful admission of the compiled gate called both verifiers
and raised the sequence and root marks. No sender condition occurs. -/
theorem admitted {s t : Frame.State} {o : Bytes} (run : OrderEscrow.Runs (gate p receiver) ctx s)
    (sel : selOf ctx = admitSel) (ok : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Marked p receiver ctx s.world t.world := by
  have g := Cmd.run_sound (Z := fun _ w' => Marked p receiver ctx s.world w') (Rv := True)
    (gate_ok (p := p) (receiver := receiver)) run.code rfl run.stack run.memory
    (by
      refine wp_set fun v0 h => ?_
      have hv : v0 = admitSel := h.trans ((sel_ev _).trans sel)
      refine ⟨fun _ => admit_wp run.stateGas run.deployed, fun ne => ?_⟩
      exact (bit_eq.mp ne hv).elim)
  rw [ok] at g
  obtain ⟨_, _, _, marked⟩ := g
  exact marked

/-- Other selectors are exactly the pre-existing leaf and read methods. -/
theorem other {s t : Frame.State} {o : Bytes} (run : OrderEscrow.Runs (gate p receiver) ctx s)
    (sel : selOf ctx ≠ admitSel) (ok : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    ∃ l, o = abi l ∧ Outcome p ctx s.world l t.world ∧ selOf ctx ≠ Sel.admitBatch ∧ selOf ctx ≠ Sel.setAnchor := by
  let Z := fun l w' => Outcome p ctx s.world l w'
  have sites : selOf ctx = Sel.proveLeaf ∨ selOf ctx = OrderEscrow.Sel.known ∨
      selOf ctx = Sel.admitted ∨ selOf ctx = Sel.latest := by
    apply Classical.byContradiction
    intro none
    have g := Cmd.run_sound (Z := fun _ _ => False)
      (Rv := True) (gate_ok (p := p) (receiver := receiver)) run.code rfl run.stack run.memory
      (by
        refine wp_set fun v0 h => ?_
        have hv : v0 = selOf ctx := h.trans (sel_ev _)
        refine ⟨fun yes => (sel (hv.symm.trans (bit_ne.mp yes))).elim, ?_⟩
        intro _
        refine wp_dispatch_sel trivial _ fun x hx h0 => ?_
        have site : selOf ctx = x.1 % 2 ^ 256 := hv.symm.trans h0
        apply False.elim
        apply none
        simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact .inl site
        · exact .inr (.inl site)
        · exact .inr (.inr (.inl site))
        · exact .inr (.inr (.inr site)))
    rw [ok] at g
    obtain ⟨_, _, _, bad⟩ := g
    exact bad
  have g := Cmd.run_sound (Z := Z) (Rv := True) (gate_ok (p := p) (receiver := receiver))
    run.code rfl run.stack run.memory (by
      refine wp_set fun v0 h => ?_
      have hv : v0 = selOf ctx := h.trans (sel_ev _)
      refine ⟨fun yes => (sel (hv.symm.trans (bit_ne.mp yes))).elim, ?_⟩
      intro _
      refine wp_dispatch_sel trivial _ fun x hx h0 => ?_
      have site : selOf ctx = x.1 % 2 ^ 256 := hv.symm.trans h0
      simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact prove_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) site
      · exact known_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) site
      · exact admitted_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) site
      · exact latest_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) site)
  rw [ok] at g
  obtain ⟨l, ret, _, out⟩ := g
  refine ⟨l, ret, out, ?_⟩
  rcases sites with e | e | e | e <;> rw [e] <;> decide

open Dreggference.Evm.SolanaRecordsWprg (traceCheck recordsWitnessInputs sat_of_traceCheck
  RecordsStatementOk solanaRecordsCircuit recordsPublicWords)

/-- Reference semantics for the receiver after the transport has opened
the fixed-program cut. Recompute the WPRG trace with the *certified* hash.
This gives a witness even without a general J128 extraction theorem. -/
def accepts (cfg : RecordsConfig) (p : Params) (schedule : Solana.Votor.Schedule)
    (seq root digest : Nat) (e : Evidence) : Bool :=
  SolanaFoldRecords.verify p schedule seq root digest e &&
    traceCheck cfg (recordsWitnessInputs cfg seq root digest e.target.bank) 1#64

/-- A portable full-witness implementation of the receiver. -/
def replay (cfg : RecordsConfig) (p : Params) (schedule : Solana.Votor.Schedule)
    (seq root digest : Nat) (e : Evidence) (l r : SolanaFoldReceipt.Trace)
    (join : Array (BitVec 64)) : Bool :=
  SolanaFoldRecords.replay p schedule seq root digest e l r join &&
    traceCheck cfg (recordsWitnessInputs cfg seq root digest e.target.bank) 1#64

structure Certified (cfg : RecordsConfig) (p : Params) (schedule : Solana.Votor.Schedule)
    (seq root digest : Nat) (e : Evidence) : Prop where
  records : Authenticated p schedule seq root digest e
  statement : RecordsStatementOk cfg p.program p.genesis seq root digest
  witness : ∃ w, (solanaRecordsCircuit cfg).Sat (recordsPublicWords cfg seq root digest 1#64) w

variable {cfg : RecordsConfig} {schedule : Solana.Votor.Schedule} {seq root digest : Nat} {e : Evidence}

theorem certified (pin : Pinned cfg p) (h : Authenticated p schedule seq root digest e)
    (ok : traceCheck cfg (recordsWitnessInputs cfg seq root digest e.target.bank) 1#64 = true) :
    Certified cfg p schedule seq root digest e := by
  obtain ⟨w, sat⟩ := sat_of_traceCheck ok
  exact ⟨h, (h.wprg pin.program pin.genesis sat).1, w, sat⟩

theorem replay_sound {l r : SolanaFoldReceipt.Trace} {join : Array (BitVec 64)}
    (pin : Pinned cfg p) (ok : replay cfg p schedule seq root digest e l r join = true) :
    Certified cfg p schedule seq root digest e := by
  simp only [replay, Bool.and_eq_true] at ok
  obtain ⟨fold, rows⟩ := ok
  exact certified pin (SolanaFoldRecords.replay_sound fold) rows

/-- The implementation obligation for the exact pair of calls made for
this batch. The schedule belongs to the receiver, never to the packet.
A client can discharge this condition by checking a transparent witness
for the same public arguments, independently of the receiver's code. -/
def ReceiverSound (cfg : RecordsConfig) (p : Params) (receiver : Receiver) (schedule : Solana.Votor.Schedule)
    (ctx : CallContext) (w : World) : Prop :=
  ∀ mid last, Ran ctx true w mid p.verifier 0 (recordsInput p ctx) [1] →
    Ran ctx true mid last receiver.val 0
      (foldInput p (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) (packet ctx)) [1] →
    ∃ e : Evidence, e.cut.Proved ∧
      accepts cfg p schedule (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) e = true

theorem receiverSound_of_replay {w : World} {l r : SolanaFoldReceipt.Trace} {join : Array (BitVec 64)}
    (ok : replay cfg p schedule (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) e l r join = true) :
    ReceiverSound cfg p receiver schedule ctx w := by
  intro mid last _ _
  simp only [replay, Bool.and_eq_true] at ok
  obtain ⟨fold, rows⟩ := ok
  obtain ⟨cut, checked⟩ := SolanaFoldRecords.replay_checks fold
  exact ⟨e, cut, by rw [accepts, checked, rows]; rfl⟩

theorem authenticated {s t : Frame.State} {o : Bytes}
    (run : OrderEscrow.Runs (gate p receiver) ctx s)
    (sel : selOf ctx = admitSel) (ok : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t))
    (deployed : SlabDeployed p ctx s.world) (pin : Pinned cfg p)
    (fold : ReceiverSound cfg p receiver schedule ctx s.world) :
    isRoot ctx t.world (at_ ctx 4) ∧
    Shown cfg p ctx s.world (envelope ctx) (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) ∧
    ∃ e, Certified cfg p schedule (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) e := by
  have marked := admitted run sel ok
  obtain ⟨accepted, mid, last, a, b⟩ := marked.checked
  obtain ⟨e, pr, checked⟩ := fold mid last a b
  simp only [accepts, Bool.and_eq_true] at checked
  obtain ⟨receipt, rows⟩ := checked
  exact ⟨marked.root, shown_of_accepted deployed pin accepted, e,
    certified pin (SolanaFoldRecords.verify_sound pr receipt) rows⟩

/-- Each marked root has a J128 call and a certified tree for the same
sequence, root and digest. -/
def Origin (cfg : RecordsConfig) (p : Params) (schedule : Solana.Votor.Schedule) (root : Nat) : Prop :=
  ∃ c w seq digest e, Shown cfg p c w (envelope c) seq root digest ∧
    Certified cfg p schedule seq root digest e

theorem preserves {s t : Frame.State} {o : Bytes}
    (run : OrderEscrow.Runs (gate p receiver) ctx s) (ok : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t))
    (pin : Pinned cfg p)
    (verifiers : selOf ctx = admitSel →
      SlabDeployed p ctx s.world ∧ ReceiverSound cfg p receiver schedule ctx s.world)
    (g : Grounded (Origin cfg p schedule) ctx s.world) :
    Grounded (Origin cfg p schedule) ctx t.world := by
  by_cases sel : selOf ctx = admitSel
  · obtain ⟨deployed, fold⟩ := verifiers sel
    obtain ⟨marked, shown, e, cert⟩ := authenticated run sel ok deployed pin fold
    have m := admitted run sel ok
    refine ⟨fun k hk r => ?_, fun k hk r => ?_⟩
    · by_cases eq : k = at_ ctx 4
      · rw [eq]; exact ⟨_, _, _, _, e, shown, cert⟩
      · exact g.roots k hk ((m.roots k hk eq).mp r)
    · obtain ⟨a, i, path, small, root, len, bound, endAt⟩ := g.leaves k hk ((m.leaves k hk).mp r)
      refine ⟨a, i, path, small, ?_, len, bound, endAt⟩
      by_cases eq : a = at_ ctx 4
      · rw [eq]; exact marked
      · exact (m.roots a small eq).mpr root
  · obtain ⟨l, _, out, no, noSet⟩ := other run sel ok
    generalize t.world = after at out ⊢
    cases out with
    | admitted _ isAdmit => exact (no isAdmit).elim
    | opened _ sibs _ was deep _ path canon _ leaves roots _ _ =>
      refine ⟨fun k hk r => g.roots k hk ((roots k hk).mp r), fun k hk r => ?_⟩
      by_cases eq : k = at_ ctx 36
      · rw [eq]; exact ⟨_, _, sibs, at_lt 4, (roots _ (at_lt 4)).mpr was, deep, canon, path⟩
      · obtain ⟨a, i, s, small, root, len, bound, endAt⟩ := g.leaves k hk ((leaves k hk eq).mp r)
        exact ⟨a, i, s, small, (roots a small).mpr root, len, bound, endAt⟩
    | anchorSet _ isSet => exact (noSet isSet).elim
    | said _ | saidRoot _ | saidAnchor _ | saidSeq _ => exact g

/-- A client with the full trace can authenticate the admission locally
without making any assumption about the fold receiver's code. -/
theorem authenticated_of_replay {l r : SolanaFoldReceipt.Trace} {join : Array (BitVec 64)}
    {s t : Frame.State} {o : Bytes}
    (run : OrderEscrow.Runs (gate p receiver) ctx s)
    (sel : selOf ctx = admitSel) (ok : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t))
    (deployed : SlabDeployed p ctx s.world) (pin : Pinned cfg p)
    (localCheck : replay cfg p schedule (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) e l r join = true) :
    isRoot ctx t.world (at_ ctx 4) ∧
    Shown cfg p ctx s.world (envelope ctx) (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) ∧
    Certified cfg p schedule (at_ ctx 36) (at_ ctx 4) (at_ ctx 68) e := by
  have m := admitted run sel ok
  exact ⟨m.root, shown_of_accepted deployed pin m.checked.1, replay_sound pin localCheck⟩

/-- A marked leaf has a path to the records root of a certified fold that was admitted. `row_of_path` says what is at its end. -/
theorem leaf {w : World} {k : Nat} (g : Grounded (Origin cfg p schedule) ctx w)
    (small : k < 2 ^ 256) (marked : isLeaf ctx w k) :
    ∃ c old seq root digest e i sibs,
      Shown cfg p c old (envelope c) seq root digest ∧
      Certified cfg p schedule seq root digest e ∧
      List.length sibs = depth ∧ i < 2 ^ depth ∧ climbs k i sibs = root := by
  obtain ⟨root, i, sibs, bound, rt, len, idx, path⟩ := g.leaves k small marked
  obtain ⟨c, old, seq, digest, e, shown, cert⟩ := g.roots root bound rt
  exact ⟨c, old, seq, root, digest, e, i, sibs, shown, cert, len, idx, path⟩

/-- **What a path to a certified root opens**: a nonzero leaf at its foot is the record of a selected account in the certified
bank's last delta, or a block of this path and one of the tree of these rows have one Keccak-256. -/
theorem row_of_path {k seq root digest i : Nat} {e : Evidence} {sibs : List Nat}
    (cert : Certified cfg p schedule seq root digest e) (live : k ≠ 0) (small : k < 2 ^ 256)
    (len : List.length sibs = depth) (idx : i < 2 ^ depth) (path : climbs k i sibs = root) :
    (∃ a, e.rows[i]? = some a ∧ SolanaFoldRecords.account p a ∈ PanZk.Solana.post e.changes ∧
        k = SolanaRecordsWprg.recordLeaf (a.bytes p)) ∨
      ShieldedIntentOnboarding.Clash (ShieldedIntentOnboarding.pathBlocks k i sibs)
        (ShieldedIntentOnboarding.treeBlocks (SolanaRecordsWprg.slotLeaves p e.rows) 0 sibs.length i) :=
  cert.records.leaf live small idx len path

structure Deployed (p : Params) (receiver : Receiver) (ctx : CallContext) (w : World) (a : Nat) : Prop where
  stateGas : ctx.block.rules.stateGas = none
  code : (gate p receiver).prog.compile = .ok (Jaune.State.get w.state (Nat.toU256 a).toAddress).code
  plain : getDelegatedCodeAddress (Jaune.State.get w.state (Nat.toU256 a).toAddress).code = none
  notPrecompile : ¬ ctx.block.rules.isPrecompile (Nat.toU256 a).toAddress
  held : w.state.Protected (Nat.toU256 a).toAddress

/-- **A yes of the gate is a marked leaf**: a `STATICCALL` of `known(leaf)` to an address that runs the gate's bytes answered `1`. -/
theorem known_marked {w w' : World} {a leaf : Nat} (hl : leaf < 2 ^ 256) (d : Deployed p receiver ctx w a) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 a).toAddress)
    (h : Ran ctx true w w' a 0 (callInput OrderEscrow.Sel.known [leaf] []) [1]) : isLeaf cG w leaf := by
  have hlen : (callInput OrderEscrow.Sel.known [leaf] []).length < 2 ^ 256 := by
    rw [callInput_length]; unfold pad32; simp only [List.length_cons, List.length_nil]; omega
  obtain ⟨ctxC, sC, o, x, h1, h2, h3, h4, h5, -, -, h8, h9, h10, h11⟩ := h.child d.stateGas hlen (by decide) d.plain d.notPrecompile
  obtain ⟨i1, i2⟩ := known_input hl
  have r : OrderEscrow.Runs (gate p receiver) ctxC sC :=
    ⟨by rw [h2]; exact d.code, by rw [h10]; exact d.stateGas, h3, h11, by rw [h4, h9]; exact d.held⟩
  have hsel : selOf ctxC = OrderEscrow.Sel.known := by unfold selOf cdRange; rw [h1]; exact i1
  have hask : at_ ctxC 4 = leaf := by unfold OrderEscrow.at_ cdRange; rw [h1]; exact i2
  obtain ⟨l, ho, out, _, _⟩ := other r (by rw [hsel]; decide) h5
  have h8 : [1] = (List.range 1).map (fun i => Bytes.toNat ((o.take 32).drop (32 * i) |>.take 32)) := h8
  rw [ho, said_of_known out hsel, one_word (by have := slot_lt ctxC sC.world (at_ ctxC 4); omega)] at h8
  have b : 1 = slot ctxC sC.world (at_ ctxC 4) % 2 := (List.cons.inj h8).1
  rw [hask, h4] at b
  unfold isLeaf
  rw [slot_congr (hG.trans h9.symm), ← b]

/-- **A yes of the gate is a leaf under a root in `A`**: a `STATICCALL` of `known(leaf)` to an address that runs the gate's bytes answered
`1`, and the marks of that account are grounded. -/
theorem known_grounded {A : Nat → Prop} {w w' : World} {a leaf : Nat} (hl : leaf < 2 ^ 256) (d : Deployed p receiver ctx w a) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 a).toAddress) (g : Grounded A cG w)
    (h : Ran ctx true w w' a 0 (callInput OrderEscrow.Sel.known [leaf] []) [1]) :
    ∃ root index sibs, A root ∧ List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs leaf index sibs = root := by
  obtain ⟨r0, i, s, a0, b0, c0, d0, e0⟩ := g.leaves leaf hl (known_marked hl d hG h)
  exact ⟨r0, i, s, g.roots r0 a0 b0, c0, d0, e0⟩

/-- **A settled order showed a record under a root in `A`.** The escrow's gate runs these bytes and its marks are grounded: the record
whose bytes the call showed has its hash `depth` levels under a root in `A`. -/
theorem settled_grounded {A : Nat → Prop} {pe : OrderEscrow.Params} {w w' : World} (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (OrderEscrow.orderId ctx) = 1) (d : Deployed p receiver ctx w pe.gate) {cG : CallContext}
    (hG : cG.recipient = (Nat.toU256 pe.gate).toAddress) (g : Grounded A cG w) :
    ∃ root index sibs, A root ∧ List.length sibs = depth ∧ index < 2 ^ depth ∧ climbs (OrderEscrow.leaf ctx) index sibs = root := by
  cases o with
  | funded _ new => rw [new] at was; exact absurd was (by decide)
  | settled w0 w1 _ to _ known => exact known_grounded (U256.toNat_lt _) d hG g known

#assert_std_axioms independent admitted other replay_sound receiverSound_of_replay authenticated authenticated_of_replay
  preserves leaf row_of_path known_marked known_grounded settled_grounded

/-- ABI encoder for two independently padded byte arrays. -/
def admitData (root seq digest : Nat) (env proof : Bytes) : Bytes :=
  callInput admitSel [root, seq, digest, 160, 192 + pad32 env.length, env.length] env ++
    abi [proof.length] ++ proof ++ List.replicate (pad32 proof.length - proof.length) 0

namespace Example

open Dreggference.Evm.Erc8551.Run

/-- Stand-ins compare the complete verifier calldata, including both offsets,
lengths and padding. The rehearsal tests the compiled gate, not either proof. -/
private def expectCall (input : Bytes) : ByteArray :=
  codeOf (.block [
    .require (eq (.env .cdsize) (.lit input.length)) 1,
    .require (eq (.hashCd 0 (.env .cdsize)) (.lit (keccakNat input))) 2,
    .ret (.ofList [1])])

private def dry : Bool := Id.run do
  let p : Params := ⟨0x7e5, 0x5eed, 0x3333, 0x4444, 0x123, 0x7e7, by decide⟩
  let recvr : Receiver := ⟨0x7e6, by decide⟩
  let addr := 0x6a7e
  let code := codeOf (gate p recvr)
  let env : Bytes := List.replicate 33 23
  let proof : Bytes := [1, 2, 3]
  let leaf := 0xfeed
  let path := (List.range depth).map SolanaRecordsWprg.emptyRoot
  let root := climbs leaf 0 path
  let digest := SolanaRecordsWprg.batchAnchorDigest p.program p.genesis 7 root 0xabc
  let expected := callInput Erc8551.Sel.verifyReceipt
    [p.vk, statementsRoot p 7 root digest, 96, env.length] env
  let base := ((default : Jaune.State).setCode (adr addr) code).setCode (adr p.verifier) (expectCall expected)
  let w := base.setCode (adr recvr.val) (expectCall (foldInput p 7 root digest proof))
  let send := fun state => sendOrder state 2000 0xa11 addr 0
  let data := admitData root 7 digest env proof
  let a := send w data
  let opened := send a.world (callInput Sel.proveLeaf ([root, leaf, 0] ++ path) [])
  let reads := fun sel args => (send opened.world (callInput sel args [])).output
  return code.size > 0 && code.size ≤ 24576 && a.ok && a.fits && opened.ok && opened.fits &&
    reads Sel.admitted [root] == abi [1] && reads Sel.latest [] == abi [7] &&
    reads OrderEscrow.Sel.known [leaf] == abi [1] &&
    (sendOrder w 2000 p.anchorAuthority addr 0 (callInput Sel.setAnchor [digest, 7, root, 0xabc] [])).reverted &&
    (send base data).reverted &&
    (send w (admitData root 7 digest env [1, 2, 4])).reverted &&
    (send w (admitData root 7 digest (env.set 0 24) proof)).reverted &&
    (send w (admitData root 8 digest env proof)).reverted &&
    (send w (data.take 228)).reverted

#guard dry

end Example

end Dreggference.Evm.WhirOrderGate.Fold
