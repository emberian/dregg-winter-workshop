-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningAccepted
import SolanaLift.LastProof.FinalClaim

/-!
# The opening at the last equality of the verifier

Read the transcript from the same proof and cap as the generated program.
Reduce its remaining comparison to the operands of the emitted multiplication
and equality check. The interpretation of each operand is stated separately.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open OracleView (Words Message)
open Opening (Msg Coin)
open PanZk.Zkvm.LastProofSteps (pubOf)

set_option autoImplicit false

noncomputable def ending (p : Plan) (cap : ByteArray) (I : Bytes) :=
  play p I (oracle p I) (Opening.phases p) (Sections.publicDigest p (circuitName p cap) I)
    (start (oracle p I) (OracleView.value p (circuitName p cap) I))

def lastValue (p : Plan) (u : Opening.VSt Ext) : Ext :=
  sumTo (fun j => CommRingOps.mul (u.table.getD j CommRingOps.zero)
    (Opening.mono (u.alpha.drop (p.bound p.rounds.length)) j)) (2 ^ p.fin)

def totalWeight (W : Nat → Ext) (u : Opening.VSt Ext) : Ext :=
  u.batches.foldl (fun w bt => CommRingOps.add w
    (Opening.batchTerm bt.1 (bt.2.2.1.map fun y => Opening.eqPow y (u.alpha.drop bt.2.2.2))
      (Opening.eqPow bt.2.1 (u.alpha.drop bt.2.2.2)))) (mle W u.alpha)

private theorem separation (p : Plan) : Front.claim + 24 ≤ (layoutOf p).x := by
  simp only [layoutOf, OpenSpec.layOf, Sections.pubAt, Front.wireN, Front.readN,
    Front.hashN, Front.rowN, Front.claim]
  omega

private theorem last_product {E : Env} {I : Bytes} {s : VSt} {a b c : Nat} (sep : SepN c a)
    (hf : (runV E I [.op .mul a a b, .same a c, .poolEnd] s).facts) :
    CommRingOps.mul (s.val a) (s.val b) = s.val c := by
  simp only [runV_eq, runS_cons, runS_nil, Step.val, Step.val1, FOp.val, VSt.fact_facts] at hf
  have h := hf.1.2
  unfold VSt.val at h
  rw [VSt.put_self, VSt.put_far _ _ sep, VSt.need_elts] at h
  exact h

attribute [local irreducible] runV mainSteps Sections.claimState stateAt words

/-- All checks except the last field equation follow from the run, unless
two distinct rows authenticate under the same Merkle commitment. -/
theorem accepts_iff_closing {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (layout : Front.Layout p) (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    let W := OracleView.weight p (circuitName p cap) I
    let u := ending p cap I
    collisionAt p cap I ∨
      (Opening.accepts p OracleView.roots (oracle p I 0) W (OracleView.value p (circuitName p cap) I)
        (trOf p cap I) = true ↔ CommRingOps.mul (lastValue p u) (totalWeight W u) = u.claim) := by
  obtain ⟨good, facts, claim, dig⟩ := opening_checked layout ok hf
  rcases checked_phases (L := layoutOf p) (E := envOf p cap false) (claim := Front.claim)
      (I := I) (σ := Sections.claimState p cap I) hp rfl good facts (separation p) loaded.roots
      ((Sections.claimState p cap I).val Front.claim) with clash | h
  · exact .inl clash
  right
  rw [dig, VSt.val_of _ claim] at h
  change (ending p cap I).ok = true ∧ (ending p cap I).alpha.length = p.n at h
  have len : (trOf p cap I).length = (Opening.phases p).length :=
    decode_length p I (oracle p I) _ (Sections.publicDigest p (circuitName p cap) I)
  let W := OracleView.weight p (circuitName p cap) I
  let u := ending p cap I
  change (u.ok && decide ((trOf p cap I).length = (Opening.phases p).length) &&
    decide (u.alpha.length = p.n) && decide (CommRingOps.mul (lastValue p u) (totalWeight W u) = u.claim)) = true ↔ _
  simp only [u, W, h.1, len, h.2, decide_true, Bool.true_and, decide_eq_true_eq]

/-- Each bad set is counted at every prefix. Its hit, if any, is at the
actual message and coin, with the exact prefix from the same input. -/
def Result (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  let tr := trOf p cap I
  let name := circuitName p cap
  ∃ bad : Nat → List Message → Msg Ext → Coin Ext → Bool,
    (∀ i pre m, i < (Opening.phases p).length →
      let cs := Opening.coinsOf p Opening.alphabet ((Opening.phases p)[i]!)
      2 ^ 128 * cs.countP (bad i pre m) ≤ cs.length) ∧
    (collisionAt p cap I ∨
     (∃ T, Opening.Close p OracleView.roots (Opening.msOf p 0) (oracle p I 0) T ∧
       Dsig.LastProof.AcceptsH p.k p.nch (pubOf (stmtOf I)) p.cols T
         (Front.coins p name I) (Front.sent p name I)) ∨
     ∃ i, ∃ h : i < tr.length, bad i (tr.take i) (tr[i]'h).1 (tr[i]'h).2 = true)

theorem result_of_decoded {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (layout : Front.Layout p)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (decoded : collisionAt p cap I ∨
      Opening.accepts p OracleView.roots (oracle p I 0) (OracleView.weight p (circuitName p cap) I)
        (OracleView.value p (circuitName p cap) I) (trOf p cap I) = true) :
    Result p cap I := by
  obtain ⟨bad, counts, sound⟩ := bound_transcript p hp layout (layoutOf p) I (circuitName p cap) H
  refine ⟨bad, counts, ?_⟩
  rcases decoded with clash | accepts
  · exact .inl clash
  right
  rcases sound accepts with ⟨T, close, opened⟩ | hit
  · exact .inl ⟨T, close, Sections.accepts p layout cap I T opened hf⟩
  · exact .inr hit

private theorem plan_layout (p : Plan) (hp : p ∈ plans) : Front.Layout p := by
  have h : p ∈ [plan6, plan7, plan8] ++ [plan9, plan10, plan17, plan18, plan19] := hp
  rcases List.mem_append.mp h with s | m
  · exact Sections.single_layout p s
  · exact Front.dimensions p ⟨p, m, rfl⟩

open Sections (sentAddr weightAddr beforeLast)

/-- The precise cut is three steps from the end of the generated verifier. -/
noncomputable def beforeClose (p : Plan) (cap : ByteArray) (I : Bytes) : VSt :=
  runV (envOf p cap false) I (beforeLast p cap) (initV I)

private theorem last_known {E : Env} {I : Bytes} {s : VSt} {a b c : Nat} (sep : SepN c a)
    (ok : (runV E I [.op .mul a a b, .same a c, .poolEnd] s).ok) :
    s.has a ∧ s.has b ∧ s.has c := by
  simp only [runV_eq, runS_cons, runS_nil, Step.val, Step.val1, VSt.fact_ok, VSt.need_ok, VSt.put_ok] at ok
  refine ⟨ok.1.2.2.1, ok.1.2.2.2.1, ?_⟩
  have h := ok.2.2
  unfold VSt.has at h
  rw [VSt.put_far _ _ sep, VSt.need_elts] at h
  exact h

/-- The three actual inputs are present. Their values satisfy the equality
even when no interpretation as an oracle transcript is given. -/
theorem emitted_product {p : Plan} {cap : ByteArray} {I : Bytes} (layout : Front.Layout p)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    let s := beforeClose p cap I
    (s.has (sentAddr p cap) ∧ s.has (weightAddr p cap) ∧ s.has Front.claim) ∧
    CommRingOps.mul (s.val (sentAddr p cap)) (s.val (weightAddr p cap)) = s.val Front.claim := by
  obtain ⟨tail, sep⟩ := Sections.last_suffix p cap layout
  rw [tail] at ok hf
  simp only [runV_eq, runS_append] at ok hf
  refine ⟨last_known (E := envOf p cap false) (I := I) sep ?_,
    last_product (E := envOf p cap false) (I := I) sep ?_⟩
  all_goals
    simp only [beforeClose, runV_eq]
    assumption

attribute [local irreducible] beforeClose ending sentAddr weightAddr

/-- Replacing the target claim by anything different from this run's
product contradicts the actual comparison at the end of the verifier. -/
#tooth tooth_changed_target : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}, Front.Layout p →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    ∀ c, let s := beforeClose p cap I
         c ≠ CommRingOps.mul (s.val (sentAddr p cap)) (s.val (weightAddr p cap)) →
         s.elts Front.claim ≠ some c := by
  intro p cap I layout ok hf c
  dsimp only
  intro hne changed
  exact hne ((VSt.val_of _ changed).symm.trans (emitted_product layout ok hf).2.symm)

/-- The three remaining algebraic identities compare exact reads with
the independently decoded polynomial, weight and folded claim. Each
side is fixed by the plan, the installed cap and the original bytes. -/
theorem decoded_of_operands {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (sent : (beforeClose p cap I).elts (sentAddr p cap) = some (lastValue p (ending p cap I)))
    (weight : (beforeClose p cap I).elts (weightAddr p cap) = some
      (totalWeight (OracleView.weight p (circuitName p cap) I) (ending p cap I)))
    (claim : (beforeClose p cap I).elts Front.claim = some (ending p cap I).claim) :
    collisionAt p cap I ∨
      Opening.accepts p OracleView.roots (oracle p I 0) (OracleView.weight p (circuitName p cap) I)
        (OracleView.value p (circuitName p cap) I) (trOf p cap I) = true := by
  have layout := plan_layout p hp
  rcases accepts_iff_closing hp layout loaded ok hf with clash | iff
  · exact .inl clash
  right
  apply iff.mpr
  rw [← VSt.val_of _ sent, ← VSt.val_of _ weight, ← VSt.val_of _ claim]
  exact (emitted_product layout ok hf).2

theorem result_of_operands {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (sent : (beforeClose p cap I).elts (sentAddr p cap) = some (lastValue p (ending p cap I)))
    (weight : (beforeClose p cap I).elts (weightAddr p cap) = some
      (totalWeight (OracleView.weight p (circuitName p cap) I) (ending p cap I)))
    (claim : (beforeClose p cap I).elts Front.claim = some (ending p cap I).claim) :
    Result p cap I :=
  result_of_decoded hp (plan_layout p hp) H hf (decoded_of_operands hp loaded ok hf sent weight claim)

open Trjitt Trjitt.Sbpf

/-- One successful machine execution supplies both the installed image
and the facts that discharge the opening and the final comparison. -/
theorem one_call (p : Plan) (hp : p ∈ [plan6, plan7, plan8]) (cap : ByteArray)
    {out : Assembled} (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata)
    (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (hrun : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (ok : (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok)
    (sent : (beforeClose p cap s.mem.byte).elts (sentAddr p cap) = some (lastValue p (ending p cap s.mem.byte)))
    (weight : (beforeClose p cap s.mem.byte).elts (weightAddr p cap) = some
      (totalWeight (OracleView.weight p (circuitName p cap) s.mem.byte) (ending p cap s.mem.byte)))
    (claim : (beforeClose p cap s.mem.byte).elts Front.claim = some (ending p cap s.mem.byte).claim) :
    Installed cap s.mem.byte ∧ Result p cap s.mem.byte := by
  have plan : p ∈ plans := List.mem_append_left [plan9, plan10, plan17, plan18, plan19] hp
  obtain ⟨loaded, hf⟩ := verifier_accepts p cap (plans_one cap p hp) ha R hro hpc hfr hfp1 hfp2 hrun ok
  exact ⟨loaded, result_of_operands plan H loaded ok hf sent weight claim⟩

/-- The same reduction on recorded executions of a cut plan. Its successful
status and the statement words copied into the final state are retained. -/
theorem recorded {p : Plan} (hp : p ∈ plans) {cap : ByteArray} {a : MachineCalls.Image p cap}
    {calls : List (MachineCalls.Call a.out)} {I state : Bytes} {base : UInt64}
    (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (sent : (beforeClose p cap I).elts (sentAddr p cap) = some (lastValue p (ending p cap I)))
    (weight : (beforeClose p cap I).elts (weightAddr p cap) = some
      (totalWeight (OracleView.weight p (circuitName p cap) I) (ending p cap I)))
    (claim : (beforeClose p cap I).elts Front.claim = some (ending p cap I).claim) :
    Installed cap I ∧ (∀ x ∈ calls, Installed cap x.entry.mem.byte) ∧
    calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
    (∀ j, j < statementWords → get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j))) ∧
    Result p cap I := by
  obtain ⟨loaded, hf⟩ := runs.accepts_installed load ok
  exact ⟨loaded, (runs.installed load).2, runs.count, runs.checked.1, runs.checked.2,
    result_of_operands hp H loaded ok hf sent weight claim⟩

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.accepts_iff_closing
  SolanaLift.LastProof.OpeningRun.emitted_product SolanaLift.LastProof.OpeningRun.tooth_changed_target
  SolanaLift.LastProof.OpeningRun.result_of_decoded
  SolanaLift.LastProof.OpeningRun.decoded_of_operands SolanaLift.LastProof.OpeningRun.result_of_operands
  SolanaLift.LastProof.OpeningRun.one_call SolanaLift.LastProof.OpeningRun.recorded
