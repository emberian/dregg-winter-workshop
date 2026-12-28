-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CheckedWeight
import SolanaLift.LastProof.ClosingClaim
import SolanaLift.LastProof.ClosingFrame
import SolanaLift.LastProof.OracleView

/-!
# From verifier execution to the opening of the installed commitment

For an accepted run with defined reads and no conflicting authenticated
rows, oracle acceptance is equivalent to a single independent check at
the last multiplication. If the polynomial is zero, the comparison forces
a zero claim for every weight. Otherwise cancellation makes agreement
with the reference weight both necessary and sufficient.

The check below is external to the emitted verifier. Its inputs are the
plan, loaded cap, original bytes and the two actual multiplication inputs.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open Sections (sentAddr weightAddr)

set_option autoImplicit false

def checkClose (p : Plan) (cap : ByteArray) (I : Bytes) (s : VSt) : Bool :=
  decide (s.elts (sentAddr p cap) = some CommRingOps.zero) || checkWeight p cap I s

private theorem cancel_weight {v w c t : Ext} (prod : CommRingOps.mul v w = c) :
    CommRingOps.mul v t = c ↔ v = CommRingOps.zero ∨ w = t := by
  constructor
  · intro eq
    by_cases z : v = CommRingOps.zero
    · exact .inl z
    exact .inr (LawfulIntegralDomain.mul_left_cancel z (prod.trans eq.symm))
  · rintro (rfl | rfl)
    · rw [LawfulCommRing.zero_mul] at prod ⊢
      exact prod
    · exact prod

private theorem read_eq {s : VSt} {a : Nat} (has : s.has a) (x : Ext) :
    s.elts a = some x ↔ s.val a = x := by
  unfold VSt.has at has
  unfold VSt.val
  cases h : s.elts a <;> simp_all

attribute [local irreducible] runV mainSteps beforeClose ending sentAddr weightAddr

/-- The first word, opening claim and transcript all come from the same
run. No oracle soundness assumption enters this equivalence. -/
theorem decoded_iff_check {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts) :
    collisionAt p cap I ∨
      (decoded p cap I ↔ checkClose p cap I (beforeClose p cap I) = true) := by
  have layout := supported_layout p hp
  rcases accepts_iff_closing hp layout loaded ok hf with clash | closing
  · exact .inl clash
  rcases weight_checked hp loaded ok hf with clash | weight
  · exact .inl clash
  rcases emitted_claim hp loaded ok hf with clash | folded
  · exact .inl clash
  obtain ⟨keep, same⟩ := closing_frame p hp cap I
  have sent := keep.trans (emitted_table hp ok)
  have claim := same.trans folded
  obtain ⟨⟨_, present, _⟩, prod⟩ := emitted_product layout ok hf
  rw [VSt.val_of _ sent, VSt.val_of _ claim] at prod
  right
  refine closing.trans ?_
  rw [checkClose, Bool.or_eq_true, decide_eq_true_eq, sent, Option.some.injEq, weight, read_eq present]
  exact cancel_weight prod

/-- A mismatch at a nonzero polynomial rules out accepting the very same
transcript unless a query conflict can be exhibited. -/
#tooth wrong_nonzero_weight : ∀ {p : Plan} {cap : ByteArray} {I : Bytes}, p ∈ plans → Installed cap I →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok →
    (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts →
    (beforeClose p cap I).elts (sentAddr p cap) ≠ some CommRingOps.zero →
    (beforeClose p cap I).elts (weightAddr p cap) ≠ some (inputWeight p (circuitName p cap) I) →
    decoded p cap I → collisionAt p cap I := by
  intro p cap I hp loaded ok hf nz bad acc
  rcases decoded_iff_check hp loaded ok hf with clash | eq
  · exact clash
  have checked := eq.mp acc
  simp only [checkClose, checkWeight, Bool.or_eq_true, decide_eq_true_eq] at checked
  exact (checked.elim nz bad).elim

/-- The counted events and the exact decoded transcript are available
together. The external computation checks no opening equation. -/
theorem checked_result {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (check : checkClose p cap I (beforeClose p cap I) = true) :
    (collisionAt p cap I ∨ decoded p cap I) ∧ Result p cap I := by
  have acc := (decoded_iff_check hp loaded ok hf).imp_right fun iff => iff.mpr check
  exact ⟨acc, result_of_decoded hp (supported_layout p hp) H hf acc⟩

open Trjitt Trjitt.Sbpf

/-- One successful machine call for a supported uncut plan. -/
theorem checked_one_call (p : Plan) (hp : p ∈ [plan6, plan7, plan8]) (cap : ByteArray)
    {out : Assembled} (ha : assemble (verifier p cap).functions (verifier p cap).data = .ok out)
    {vm v : VmState} {s : St} (R : VRel vm s) (hro : vm.mem.rodata.data = out.image.rodata)
    (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    (hfp1 : 0x200000000 ≤ (vm.getReg fp).toNat) (hfp2 : (vm.getReg fp).toNat ≤ 0x200000000 + 4096 * 64)
    {k : Nat} (hrun : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (ok : (runV (envOf p cap false) s.mem.byte (mainSteps p cap false) (initV s.mem.byte)).ok)
    (check : checkClose p cap s.mem.byte (beforeClose p cap s.mem.byte) = true) :
    Installed cap s.mem.byte ∧ (collisionAt p cap s.mem.byte ∨ decoded p cap s.mem.byte) ∧
    Result p cap s.mem.byte := by
  have plan : p ∈ plans := List.mem_append_left [plan9, plan10, plan17, plan18, plan19] hp
  obtain ⟨loaded, hf⟩ := verifier_accepts p cap (plans_one cap p hp) ha R hro hpc hfr hfp1 hfp2 hrun ok
  exact ⟨loaded, checked_result plan H loaded ok hf check⟩

/-- Recorded calls of the same image also recover the final status and
the statement copied into the state account. -/
theorem checked_recorded {p : Plan} (hp : p ∈ plans) {cap : ByteArray} {a : MachineCalls.Image p cap}
    {calls : List (MachineCalls.Call a.out)} {I state : Bytes} {base : UInt64}
    (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (check : checkClose p cap I (beforeClose p cap I) = true) :
    Installed cap I ∧ (∀ x ∈ calls, Installed cap x.entry.mem.byte) ∧
    calls.length = p.cuts.length + 1 ∧ get64 state base = 2 ∧
    (∀ j, j < statementWords → get64 state (base + adr (saidAt + 8*j)) = get64 I (adr (statementAt + 8*j))) ∧
    (collisionAt p cap I ∨ decoded p cap I) ∧ Result p cap I := by
  obtain ⟨loaded, hf⟩ := runs.accepts_installed load ok
  exact ⟨loaded, (runs.installed load).2, runs.count, runs.checked.1, runs.checked.2,
    checked_result hp H loaded ok hf check⟩

/-- Without query collisions, the recorded machine calls and independent
weight check suffice for acceptance of the input transcript. This step
does not use the oracle soundness hypothesis. -/
theorem decoded_of_recorded {p : Plan} (hp : p ∈ plans) {cap : ByteArray} {a : MachineCalls.Image p cap}
    {calls : List (MachineCalls.Call a.out)} {I state : Bytes} {base : UInt64}
    (runs : MachineCalls.Recorded a calls I state base)
    (load : ∀ x ∈ calls, x.vm.mem.rodata.data = a.out.image.rodata)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok)
    (check : checkClose p cap I (beforeClose p cap I) = true)
    (clear : ¬ collisionAt p cap I) : decoded p cap I := by
  obtain ⟨loaded, hf⟩ := runs.accepts_installed load ok
  exact ((decoded_iff_check hp loaded ok hf).resolve_left clear).mpr check

private theorem plans_cols_none {p : Plan} (hp : p ∈ plans) : p.cols = none := by
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Supply the receipt interface with the words read at the emitted layout.
Agreement follows directly from the emitted verifier run without any external
operand check. -/
noncomputable def checkedView {p : Plan} {cap : ByteArray} {I : Bytes} (hp : p ∈ plans)
    (H : Opening.OpeningSound p Opening.alphabet Opening.generators (Opening.msOf p) False)
    (loaded : Installed cap I)
    (ok : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).ok) :
    OracleView.View p cap I where
  alphabet := Opening.alphabet
  ms := Opening.msOf p
  plan := ⟨p, hp, rfl⟩
  bounds := fun _ _ h => by rw [plans_cols_none hp] at h; cases h
  aligned := fun _ _ h => by rw [plans_cols_none hp] at h; cases h
  loaded := loaded
  ok := ok
  sound := fun _ => H id

/-- If every close table fails the public checks, a collision-free view
of a successful verifier must contain a bad draw in the actual transcript.
In particular this applies to the view constructed by `checkedView`. -/
theorem hit_of_no_table {p : Plan} {cap : ByteArray} {I : Bytes} (v : OracleView.View p cap I)
    (hp : Front.Layout p)
    (hc : ∀ D R, p.cols = some (D, R) → D + 64 ≤ 2 ^ p.k ∧ R + 64 ≤ 2 ^ p.k)
    (hf : (runV (envOf p cap false) I (mainSteps p cap false) (initV I)).facts)
    (clear : ¬ v.collision)
    (reject : ∀ T, Opening.Close p OracleView.roots (v.ms 0) (v.words 0) T →
      ¬ Dsig.LastProof.AcceptsH p.k p.nch (PanZk.Zkvm.LastProofSteps.pubOf (stmtOf I)) p.cols T
        (Front.coins p (circuitName p cap) I) (Front.sent p (circuitName p cap) I)) :
    v.Hit := by
  rcases v.opened hp hc hf with ⟨T, close, opened⟩ | broken
  · exact (reject T close (Sections.accepts p hp cap I T opened hf)).elim
  · exact Or.resolve_left broken clear

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.decoded_iff_check
  SolanaLift.LastProof.OpeningRun.wrong_nonzero_weight SolanaLift.LastProof.OpeningRun.checked_result
  SolanaLift.LastProof.OpeningRun.checked_one_call SolanaLift.LastProof.OpeningRun.checked_recorded
  SolanaLift.LastProof.OpeningRun.decoded_of_recorded SolanaLift.LastProof.OpeningRun.checkedView
  SolanaLift.LastProof.OpeningRun.hit_of_no_table
