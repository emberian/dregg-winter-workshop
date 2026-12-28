-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowRecorded
import Dsig.Verifier.FlatCHidEnd

/-!
# The retained Flow batch at the installed receiver

The host runs the pinned full-wire admission verifier. Its successful
return includes the complete duplex, even past the opening boundary.
Compare those results position by position before giving a parent its
receiver. The registry, signature operation and actual ledger reads
come from the caller. The saved packet and its claimed recordings have
no authority to install any of them.

The list checked here has the order of the proof heap. The same check
can be used when the joint receiver replaces a proposed window by the
one reconstructed from the predecessor. No proof table is copied.
-/

namespace PanZk.Zkvm.ShieldedFlowRegistered

open PanZk.Zkvm.ShieldedFlowPublic
open PanZk.Zkvm.ShieldedFlowRecorded
open PanZk.Zkvm.ShieldedFlowShares (Words)
open PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SolanaSquared.Book (Dg Word)
open PanZk.Zkvm.SemVmLinks (heapOf)
open Dsig.Spine.FlowAdmissionCodec (decode encode mulCount)
open Dsig.Verifier Dsig.Verifier.FlatCHidModel
open Dsig.BinField (BinExt320)

set_option autoImplicit false

/-- The order and fields of a Rust DuplexCallRecord. -/
structure DuplexCall where
  reset : Bool
  squeeze : Bool
  blockLength : Nat
  state : List UInt64
  deriving DecidableEq

deriving instance DecidableEq for Recording

/-- The rest of flow_admit::record::Recording, alongside the projection
read by the typed receiver. Include the position of the PCS opening,
all squeezed blocks and the entire list of permutation calls. -/
structure Capture where
  input : Recording
  opening : Nat × Nat × Nat
  squeezed : List (List UInt64)
  calls : List DuplexCall
  deriving DecidableEq

structure Saved where
  packet : Retained
  runs : List Capture

/-- The installation is fixed independently of the proposed records.
A successful admission operation includes the bound opening check. -/
structure Host where
  record : Call → Option Capture
  signature : Words → Words → List UInt8 → Bool
  fission : List UInt8
  descriptor : Words
  circuit : TransparentHiding.Circuit

def Host.registration (h : Host) : Registration :=
  ⟨fun c => (h.record c).map Capture.input, h.signature, h.fission, h.descriptor, h.circuit⟩

def request (p : Prior) (t : SemVmLinks.Trace) (b : BatchInput) (a : Admission) :=
  a.call ⟨0, by decide⟩ (frameAt (heapOf t.arena)).market p.ladder b.epoch

def requests (p : Prior) (t : SemVmLinks.Trace) (b : BatchInput) :=
  b.batch.admissions.map (request p t b)

/-- Compare the complete vector, including length and order. Fail fast on
a refused call, a different transcript or either unmatched tail. -/
def compareRuns (verify : Call → Option Capture) : List Call → List Capture → Bool
  | [], [] => true
  | c :: cs, r :: rs => decide (verify c = some r) && compareRuns verify cs rs
  | _, _ => false

theorem compareRuns_iff (verify : Call → Option Capture) (cs : List Call) (rs : List Capture) :
    compareRuns verify cs rs = true ↔ cs.mapM verify = some rs := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp [compareRuns]
  | cons c cs ih =>
    cases rs <;> cases eq : verify c <;>
      simp [compareRuns, List.mapM_cons, eq, ih, Option.bind_eq_some_iff]
    exact and_comm

theorem run_at {verify : Call → Option Capture} {cs : List Call} {rs : List Capture}
    (ok : compareRuns verify cs rs = true) :
    cs.length = rs.length ∧ ∀ i (hi : i < cs.length),
      ∃ r, rs[i]? = some r ∧ verify cs[i] = some r := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp_all [compareRuns]
  | cons c cs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len, all⟩ := ih tail
      refine ⟨by simp [len], ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨r, rfl, of_decide_eq_true head⟩
      | succ j => exact all j (Nat.lt_of_succ_lt_succ hi)

/-- Memoize only complete matching calls, including proof bytes, profile,
context, public words and the specialized SLBC4. For any other request
the original verifier remains responsible. -/
private def equalCall (x y : Call) : Bool :=
  decide (x.profile = y.profile ∧ x.publicWords = y.publicWords ∧ x.context = y.context ∧
    x.proof = y.proof ∧ x.slbc.data = y.slbc.data)

private theorem equalCall_eq {x y : Call} (ok : equalCall x y = true) : x = y := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true ok
  cases x
  cases y
  simp only at a b c d e
  cases a; cases b; cases c; cases d
  congr 1
  exact ByteArray.ext e

private def memo (fallback : Verify) : List Call → List Capture → Verify
  | c :: cs, r :: rs => fun x => if equalCall x c then some r.input else memo fallback cs rs x
  | _, _ => fallback

private theorem memo_eq {h : Host} {cs : List Call} {rs : List Capture}
    (ok : compareRuns h.record cs rs = true) :
    memo h.registration.verify cs rs = h.registration.verify := by
  induction cs generalizing rs with
  | nil => rfl
  | cons c cs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      funext x
      simp only [memo, ih tail]
      split
      · rename_i eq
        have same := equalCall_eq eq
        subst c
        change some r.input = (h.record x).map Capture.input
        rw [of_decide_eq_true head]
        rfl
      · rfl

/-- Run at the exact predecessor, before substituting a cached receiver.
The signed replies are compared as complete pairs, in basis and then
extra-seat order. The parent itself must still verify every signature. -/
def register (h : Host) (p : Prior) (t : SemVmLinks.Trace) (b : BatchInput) (s : Saved) :
    Option Registration :=
  if decide (2 ≤ b.batch.admissions.length ∧ b.batch.admissions.length ≤ 48) &&
      current b.epoch p.joint.flow p.joint.epoch.toNat p.seq.toNat then
    let cs := requests p t b
    if decide (s.packet = retained p t b) && compareRuns h.record cs s.runs then
      some {h.registration with verify := memo h.registration.verify cs s.runs}
    else none
  else none

variable {h : Host} {p : Prior} {t : SemVmLinks.Trace} {b : BatchInput} {s : Saved}
  {g : Registration} {root : Dg} {inbox : Word} {e : Effect}

theorem registered (ok : register h p t b s = some g) :
    g = h.registration ∧ s.packet = retained p t b ∧
    compareRuns h.record (requests p t b) s.runs = true := by
  dsimp only [register] at ok
  obtain ⟨_, ok⟩ := guards_passed ok
  obtain ⟨test, ret⟩ := guards_passed ok
  obtain ⟨packet, all⟩ := Bool.and_eq_true_iff.mp test
  rw [memo_eq all] at ret
  exact ⟨(Option.some.inj ret).symm, of_decide_eq_true packet, all⟩

def reopen (h : Host) (root : Dg) (inbox : Word) (p : Prior) (t : SemVmLinks.Trace)
    (b : BatchInput) (s : Saved) : Option Effect :=
  (register h p t b s).bind fun active => execute active root inbox p t b

theorem reopened (ok : reopen h root inbox p t b s = some e) :
    replay h.registration root inbox p t b s.packet = some e ∧
    executeParent h.registration.install root inbox p t b = some e ∧
    (requests p t b).mapM h.record = some s.runs := by
  obtain ⟨_, reg, run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl, packet, all⟩ := registered reg
  exact ⟨by rw [ShieldedFlowRecorded.replay, ite_eq_left packet]; exact run, run, (compareRuns_iff ..).mp all⟩

private theorem collect {verify : Call → Option Capture} {cs : List Call}
    (all : ∀ c ∈ cs, ∃ r, verify c = some r) : ∃ rs, compareRuns verify cs rs = true := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨r, hit⟩ := all c List.mem_cons_self
    obtain ⟨rs, tail⟩ := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    exact ⟨r :: rs, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hit, tail⟩⟩

/-- The added checks preserve every successful original execution. Its
actual verifier results produce a complete record without another witness. -/
theorem complete (ok : executeParent h.registration.install root inbox p t b = some e) :
    ∃ rs, reopen h root inbox p t b ⟨retained p t b, rs⟩ = some e := by
  obtain ⟨_, parentOk, _, accepted⟩ := executeParent_sound ok
  obtain ⟨_, _, _, _, _, _, _, _, records⟩ := executed (g := h.registration) parentOk
  have pass := accepted.admission
  unfold admitted at pass
  obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp pass
  have now := (Bool.and_eq_true_iff.mp head).1
  have order := (Bool.and_eq_true_iff.mp rest).1
  obtain ⟨lo, hi, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp order).1
  have all : ∀ c ∈ requests p t b, ∃ r, h.record c = some r := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, r, _, hit, _⟩ := records _ ha
    change (h.record (request p t b a)).map Capture.input = some r at hit
    cases found : h.record (request p t b a) with
    | none => rw [found] at hit; contradiction
    | some x => exact ⟨x, rfl⟩
  obtain ⟨rs, saved⟩ := collect all
  refine ⟨rs, ?_⟩
  have count := decide_eq_true (And.intro lo hi)
  simp only [reopen, register, count, now, Bool.and_self, ↓reduceIte, decide_true, saved,
    memo_eq saved]
  exact ok

/-- Exact rejection controls, independent of the proposed outcome. -/
theorem changed (ok : reopen h root inbox p t b s = some e) {other : Saved}
    (diff : s.packet ≠ other.packet ∨ s.runs ≠ other.runs) :
    reopen h root inbox p t b other = none := by
  cases run : reopen h root inbox p t b other with
  | none => rfl
  | some _ =>
    obtain ⟨reg, _, all⟩ := reopened ok
    obtain ⟨reg', _, all'⟩ := reopened run
    have bytes := (replay_checked reg).2.1.trans (replay_checked reg').2.1.symm
    exact False.elim (diff.elim (fun h => h bytes) (fun h => h (Option.some.inj (all.symm.trans all'))))

/-! ## The operations of the host

The public parts of the model below are read from the actual recording
and its canonical SLP1. The arena supplies the message boundaries and
bank slot assignments. It must implement FlatCHidEnd.OpsSound at these
values. Neither those externs nor the PCS opening are certified by
comparing public bytes. The bank is a proof variable only.
-/

open Dsig.Verifier.FlatCHidEnd
open Dsig.Verifier.SlabStatement (stmtWords bytesWords)
open Dsig.Spine.BinPcsVerify (extsBytes)

abbrev Proof := Dsig.Spine.FlowAdmissionCodec.Proof

/-- A range in the verifier's received values with a bank slot for
each padded value. A clear value uses none. -/
abbrev Slice := Nat × List (Option Nat)

def sent (xs : List BinExt320) (part : Slice) :=
  ((xs.drop part.1).take part.2.length).zip part.2

structure Layouts where
  run : Nat → List BinExt320 → Nat → Slice
  batch : List BinExt320 → Nat → Slice

def recordedEnv (r : Recording) (proof : Proof) (E : HFlatEnv BinExt320) (l : Layouts) :
    HFlatEnv BinExt320 :=
  { E with
    w := r.word
    Ph := fun i ch tag =>
      sent ((proof.runs[i]?.map (·.sent)).getD []) (l.run i ch tag)
    cbPh := fun ch tag => sent proof.batchSent (l.batch ch tag)
    se := fun i => { E.se i with msg := fun tag =>
      match proof.runs[i]? with
      | none => []
      | some row => match tag with
        | 0 => row.products
        | 1 => row.cross
        | 2 => row.opened
        | _ => [] } }

/-- The binding slice holds for every interpretation. Interpreting
the ending additionally needs the installed operations and bank opening.
For the compiled host the operations are Supplied.extern. -/
def Interpretation (r : Recording) (c : Call) (proof : Proof) : Prop :=
  ∀ (E : HFlatEnv BinExt320) (l : Layouts) (bank : Nat → BinExt320),
    let env := recordedEnv r proof E l
    (∃ pre post : List (FlatFS.TOp BinExt320),
      (FlatC.verify (T := HTk env bank) HFlatSt.init).log =
        pre ++ (stmtWords (bytesWords c.gateDigest) c.pub c.ctx).map FlatFS.TOp.absorb ++ post ∧
      pre.length = (before r c proof).length + 6) ∧
    ∀ (X : Supplied) (cx : UInt64) (A : HFArena BinExt320),
      OpsSound X cx env A → A.ok = true → Opened A bank →
      Ended env A bank ∨ FoldMiss env A bank ∨ ProductMiss env bank

theorem interpreted {r : Recording} {c : Call} {proof : Proof} (ok : r.check c proof = true) :
    Interpretation r c proof := by
  intro E l bank env
  exact ⟨absorbed ok env bank rfl, fun _ _ _ ops accepted opening => accepts ops accepted bank opening⟩

/-- Preserve the actual order of the calls. The output recording of each
uses the same statement, canonical proof, product arrays and claim batch.
The original word-only receiver would refuse this proof. -/
theorem admissions (ok : reopen h root inbox p t b s = some e) :
    s.runs.length = b.batch.admissions.length ∧
    ∀ i (hi : i < b.batch.admissions.length),
      let a := b.batch.admissions[i]
      let c := request p t b a
      ∃ r proof, s.runs[i]? = some r ∧ h.record c = some r ∧
        decode c.proof = some proof ∧ encode proof = c.proof ∧
        proof.mulProofs.length = mulCount ∧ c.profile.val = 0 ∧
        r.input.check c proof = true ∧ r.input.runs = proof.runs.map runWords ∧
        r.input.batch = bytesWords (extsBytes proof.batchSent) ∧
        Dsig.Spine.UniformZkByteCodec.decodeSlabProofWire c.proof = none ∧
        Interpretation r.input c proof ∧
        s.packet.admissions[i]? = some (ciphertext (frameAt (heapOf t.arena)).market.venue a) := by
  obtain ⟨replayed, run, calls⟩ := reopened ok
  obtain ⟨len, pos⟩ := run_at ((compareRuns_iff ..).mpr calls)
  obtain ⟨_, parentOk, _, _⟩ := executeParent_sound run
  obtain ⟨_, _, _, _, _, _, _, _, records⟩ := executed (g := h.registration) parentOk
  refine ⟨by simpa only [requests, List.length_map] using len.symm, ?_⟩
  intro i hi
  obtain ⟨saved, nth, verified⟩ := pos i (by simpa only [requests, List.length_map] using hi)
  simp only [requests, List.getElem_map] at verified
  obtain ⟨proof, recd, parsed, fetched, matchProof, canon, count, profile, runs, batch, _⟩ :=
    records _ (List.getElem_mem hi)
  change (h.record (request p t b b.batch.admissions[i])).map Capture.input = some recd at fetched
  rw [verified, Option.map_some] at fetched
  cases Option.some.inj fetched
  refine ⟨saved, proof, nth, verified, parsed, canon, count, profile, matchProof, runs, batch,
    Dsig.Spine.FlowAdmissionCodec.word_only_rejects parsed, interpreted matchProof, ?_⟩
  rw [(replay_checked replayed).2.1]
  exact (List.getElem?_map ..).trans (by rw [List.getElem?_eq_getElem hi]; rfl)

/-- All replies, including the extras beyond the interpolation threshold.
Signature checks are independent of the seat's proof on the summed U. -/
theorem replies (ok : reopen h root inbox p t b s = some e) :
    let batch := b.batch
    let k := b.epoch
    let m := (frameAt (heapOf t.arena)).market
    let ys := batch.submitted m p.ladder k
    s.packet.replies.length = batch.ids.length ∧ batch.ids.Nodup ∧
    batch.basis.length = k.threshold ∧ (∀ i ∈ batch.extra, batch.extraOk i = true) ∧
    ∀ j (hj : j < batch.ids.length), let i := batch.ids[j]
      let a := batch.replies i
      s.packet.replies[j]? = some (signedReply a (batch.signatures i), proofBytes a) ∧
      i = a.id ∧ i < k.pubkeys.length ∧ a.seq = p.seq.toNat ∧ a.venue = k.venue ∧
      (batch.signatures i).length = 64 ∧
      h.signature (k.pubkeys.getD i []) a.message (batch.signatures i) = true ∧
      a.check k p.seq.toNat (ShieldedFlowAggregate.sumU ys) (ShieldedFlowAggregate.digestU m ys) = true := by
  obtain ⟨replayed, run, _⟩ := reopened ok
  have packet := (replay_checked replayed).2.1
  obtain ⟨_, _, _, accepted⟩ := executeParent_sound run
  have pass := accepted.admission
  unfold admitted at pass
  obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp pass
  have cur := (Bool.and_eq_true_iff.mp head).1
  have shape := (Bool.and_eq_true_iff.mp cur).1
  obtain ⟨_, _, _, _, _, _, size, _⟩ := of_decide_eq_true shape
  obtain ⟨bounds, hits⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).2
  obtain ⟨num, _, distinct, _⟩ := of_decide_eq_true bounds
  obtain ⟨all, extra⟩ := Bool.and_eq_true_iff.mp hits
  intro batch k m ys
  refine ⟨?_, distinct, num, List.all_eq_true.mp extra, ?_⟩
  · rw [packet]; exact List.length_map _
  intro j hj
  obtain ⟨aId, results⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp all _ (List.getElem_mem hj))
  obtain ⟨idEq, sigLen⟩ := of_decide_eq_true aId
  obtain ⟨signature, verified⟩ := Bool.and_eq_true_iff.mp results
  have auth := (Bool.and_eq_true_iff.mp verified).1
  obtain ⟨bound, venue, seq, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp auth).1
  refine ⟨?_, idEq, ?_, seq, venue, sigLen, signature, verified⟩
  · rw [packet]
    exact (List.getElem?_map ..).trans (by rw [List.getElem?_eq_getElem hj]; rfl)
  · dsimp only [k]
    rw [size, idEq]
    exact bound

#assert_std_axioms compareRuns_iff run_at registered reopened complete changed interpreted admissions replies

end PanZk.Zkvm.ShieldedFlowRegistered
