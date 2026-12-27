import Dsig.Compiler.SlabCallDefer
import Dsig.Verifier.SlbcCheckCUses
import Dsig.Spine.SlabRowExtraction
import Dsig.Piop.TwistWideDefects

/-! # Deferred calls from cross-table evaluations

`dsig_slab::deferred` compares one input or output port across a power-of-two
range of instances. In the two logical tables, the low coordinates are the
word bit and the high coordinates the instance. The port index is fixed.
Two claims for the same value imply equal evaluations at that point.
More such points than the multilinear root bound force every port bit.

Here the table is already in logical instance order, as in `Linked`. The
argument starts after wiring and opening the two tables. It does not
decode the physical placement of ranges in the Rust table.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.UniformZkVerifySound (RowProvers rowCounts sat_of_row_counts)

set_option autoImplicit false

variable {R : Type} [LawfulField R] [DecidableEq R]

/-- The two opened multilinears agree more often than the root bound. -/
def agreeOften (S : List R) (n : Nat) (x y : Nat → R) : Bool :=
  decide (n * S.length ^ n <
    ((tuples S n).filter fun u => decide (mle x u = mle y u)).length * S.length)

theorem eq_of_agreement {S : List R} (nd : S.Nodup) {n : Nat} {x y : Nat → R}
    (h : agreeOften S n x y = true) {i : Nat} (hi : i < 2 ^ n) : x i = y i := by
  apply Classical.byContradiction
  intro bad
  have bound := mle_zero_count S nd (fun j => sub (x j) (y j)) n
    ⟨i, hi, fun hz => bad (eq_of_sub_eq_zero hz)⟩
  have subcount := length_filter_mono (tuples S n) (fun u => decide (mle x u = mle y u))
    (fun u => decide (mle (fun j => sub (x j) (y j)) u = zero)) (by
      intro u _ ok
      apply decide_eq_true
      rw [mle_sub, of_decide_eq_true ok, LawfulCommRing.sub_self])
  exact Nat.not_le.mpr (of_decide_eq_true h) (Nat.le_trans (Nat.mul_le_mul_right _ subcount) bound)

abbrev Ports := Nat → List (BitVec 64)

/-- The range starts at instance `start` in the block. Index the bit first. -/
def portBits (lw start q : Nat) (x : Ports) (i : Nat) : R :=
  bitVal (((x (start + i / 2 ^ lw)).getD q 0#64).getLsbD (i % 2 ^ lw))

/-- Equality of a single projected word in any covered lane. -/
theorem lowWord_of_port {S : List R} (nd : S.Nodup) {lw start g q : Nat} {x y : Ports}
    (h : agreeOften S (lw + g) (portBits lw start q x) (portBits lw start q y) = true)
    {k : Nat} (lo : start ≤ k) (hi : k < start + 2 ^ g) :
    lowWord (2 ^ lw) ((x k).getD q 0#64) = lowWord (2 ^ lw) ((y k).getD q 0#64) := by
  unfold lowWord
  apply congrArg (fun v : BitVec (2 ^ lw) => v.setWidth 64)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have idx : j + 2 ^ lw * (k - start) < 2 ^ (lw + g) := by
    rw [Nat.pow_add]
    have hmul := Nat.mul_le_mul_left (2 ^ lw) (show k - start + 1 ≤ 2 ^ g by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have e := Wide.bitVal_inj (eq_of_agreement nd h idx)
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_sub_of_le lo, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj] at e
  simpa only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and] using e

/-- The table carries zero-extended words. Check this and the arity
independently of the evaluation test. -/
def comparePorts (S : List R) (lw k start g : Nat) (x y : Ports) : Bool :=
  decide ((x k).length = (y k).length) && decide ((y k).map (lowWord (2 ^ lw)) = y k) &&
    (List.range (x k).length).all fun q =>
      agreeOften S (lw + g) (portBits lw start q x) (portBits lw start q y)

theorem comparePorts_sound {S : List R} (nd : S.Nodup) {lw k start g : Nat} {x y : Ports}
    (lo : start ≤ k) (hi : k < start + 2 ^ g)
    (h : comparePorts S lw k start g x y = true) : y k = (x k).map (lowWord (2 ^ lw)) := by
  simp only [comparePorts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨len, canon⟩, pts⟩ := h
  refine canon.symm.trans (Eq.symm ?_)
  apply List.ext_getElem
  · simp only [List.length_map, len]
  intro q hx hy
  simp only [List.length_map] at hx hy
  rw [List.getElem_map, List.getElem_map]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    Option.getD_some] using lowWord_of_port nd (pts q hx) lo hi

/-- Each real instance chooses a covering range (start and log size).
The receiver rejects a missing table entry even for a zero-port call. -/
def compareBlock (S : List R) (lw : Nat) (T : Table) (first : Nat) (b : CallBlock)
    (w : Nat → BitVec 64) (ranges : Nat → Nat × Nat) : Bool :=
  let x := fun i => b.ports.getD i ([], [])
  let y := fun i => T.getD (first + i) ([], [])
  (List.range b.ports.length).all fun k =>
    let (start, g) := ranges k
    decide (first + k < T.length ∧ start ≤ k ∧ k < start + 2 ^ g) &&
    comparePorts S lw k start g (fun i => (x i).1.map w) (fun i => (y i).1) &&
    comparePorts S lw k start g (fun i => (x i).2.map w) (fun i => (y i).2)

theorem linked_of_evaluations {S : List R} (nd : S.Nodup) {lw : Nat} {T : Table} {first : Nat}
    {b : CallBlock} {w : Nat → BitVec 64} {ranges : Nat → Nat × Nat}
    (h : compareBlock S lw T first b w ranges = true) : Linked (lowWord (2 ^ lw)) T first b w := by
  intro k p hp
  have ok := List.all_eq_true.mp h k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).1)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨inT, lo, hi⟩, ins⟩, outs⟩ := ok
  rw [List.getElem?_eq_getElem inT]
  apply congrArg some
  apply Prod.ext
  · simpa only [List.getD_eq_getElem?_getD, hp, List.getElem?_eq_getElem inT, Option.getD_some]
      using comparePorts_sound nd lo hi ins
  · simpa only [List.getD_eq_getElem?_getD, hp, List.getElem?_eq_getElem inT, Option.getD_some]
      using comparePorts_sound nd lo hi outs

/-- Range schedules are indexed by the first table entry of the block. -/
abbrev Ranges := Nat → Nat → Nat × Nat

def compareBlocks (S : List R) (lw : Nat) (T : Table) (w : Nat → BitVec 64) (ranges : Ranges) :
    Nat → List CallBlock → Bool
  | _, [] => true
  | first, b :: bs => compareBlock S lw T first b w (ranges first) &&
      compareBlocks S lw T w ranges (first + b.ports.length) bs

theorem linkedAll_of_evaluations {S : List R} (nd : S.Nodup) {lw : Nat} {T : Table}
    {w : Nat → BitVec 64} {ranges : Ranges} {first : Nat} {bs : List CallBlock}
    (h : compareBlocks S lw T w ranges first bs = true) :
    LinkedAll (lowWord (2 ^ lw)) T first bs w := by
  induction bs generalizing first with
  | nil => trivial
  | cons b bs ih =>
    simp only [compareBlocks, Bool.and_eq_true] at h
    exact ⟨linked_of_evaluations nd h.1, ih h.2⟩

noncomputable def compareSteps (S : List R) (lw : Nat) (T : Table) (ranges : Ranges)
    (provers : DeferStep → RowProvers) : Nat → List DeferStep → Bool
  | _, [] => true
  | first, s :: ss =>
    rowCounts s.circuit.base s.pubIo s.w (provers s) &&
    compareBlocks S lw T s.w ranges first s.deferred &&
    compareSteps S lw T ranges provers (first + s.instances) ss

/-- The row experiment and the range tests use the same step witness.
Kept calls are discharged by their individual main-proof or table proofs. -/
theorem mainAll_of_counts {S : List R} (nd : S.Nodup) {co : Coprocessor} {lw : Nat} {T : Table}
    {ranges : Ranges} {provers : DeferStep → RowProvers} {first : Nat} {ss : List DeferStep}
    (schedule : ∀ s ∈ ss, s.circuit.calls = s.kept ++ s.deferred ∧
      (∀ b ∈ s.deferred, b.co = co) ∧ (∀ b ∈ s.kept, BlockOk s.w b))
    (h : compareSteps S lw T ranges provers first ss = true) :
    MainAll co (lowWord (2 ^ lw)) T first ss := by
  induction ss generalizing first with
  | nil => trivial
  | cons s ss ih =>
    simp only [compareSteps, Bool.and_eq_true] at h
    obtain ⟨split, defer, kept⟩ := schedule s (List.mem_cons_self ..)
    have base := sat_of_row_counts h.1.1
    have inline := sat_of_calls ⟨s.circuit.base, s.kept⟩ s.pubIo s.w base kept
    exact ⟨⟨split, defer, base, inline.2, linkedAll_of_evaluations nd h.1.2⟩,
      ih (fun t ht => schedule t (List.mem_cons_of_mem _ ht)) h.2⟩

/-- Finish the ARX case with the table's advice relation. -/
theorem block_of_counts {S : List R} (nd : S.Nodup) {lw : Nat} (width : 2 ^ lw ≤ 64)
    (prog : Arx.Prog (2 ^ lw)) {T : Table} {ranges : Ranges} {provers : DeferStep → RowProvers}
    {first : Nat} {ss : List DeferStep}
    (table : ∀ e ∈ T, ∃ adv, Arx.Rel prog (e.1.map (·.setWidth (2 ^ lw))) adv
      (e.2.map (·.setWidth (2 ^ lw))))
    (schedule : ∀ s ∈ ss, s.circuit.calls = s.kept ++ s.deferred ∧
      (∀ b ∈ s.deferred, b.co = arxCo (2 ^ lw) prog) ∧ (∀ b ∈ s.kept, BlockOk s.w b))
    (h : compareSteps S lw T ranges provers first ss = true) :
    ∀ s ∈ ss, s.circuit.Sat s.pubIo s.w :=
  block_sat _ _ (arx_relProj _ width prog) T (arx_tableSat _ prog T table)
    ss first (mainAll_of_counts nd schedule h)

/-- Two lanes with two-bit words. An unrelated entry precedes the block.
Swapping the entries preserves their multiset. Adding four preserves all
evaluated low bits. Neither change is accepted. -/
example :
    let S := [Fp61.ofNat 0, Fp61.ofNat 1, Fp61.ofNat 2]
    let co := arxCo 2 ⟨1, [], [0]⟩
    let b : CallBlock := ⟨co, [⟨2, [(0, 1)], [(0, 1)]⟩]⟩
    let entry := fun (x : BitVec 64) => ([x], [x])
    let check := fun T => compareBlock S 1 T 1 b (fun i => BitVec.ofNat 64 (5 + i)) (fun _ => (0, 1))
    check [entry 0, entry 1, entry 2] = true ∧
    check [entry 0, entry 2, entry 1] = false ∧
    check [entry 0, entry 1, entry 6] = false ∧
    check [entry 0, entry 1] = false ∧
    check [entry 0, entry 1, ([2], [2, 0])] = false ∧
    check [entry 0, entry 1, ([2], [1])] = false := by decide +kernel

#assert_std_axioms eq_of_agreement lowWord_of_port comparePorts_sound linked_of_evaluations
  linkedAll_of_evaluations mainAll_of_counts block_of_counts

section Disclosed

open Dsig.Verifier.SlbcCheckC Dsig.Verifier.SlbcCheckCSound Dsig.Verifier.SlbcCheckCUses
open Dsig.Compiler.SlabCircuit.Slbc

/-- A disclosed step carries the SLCL bytes for the base and kept calls.
The typed schedule fixes the program of every kept block. The deferred
blocks all use the table's coprocessor. -/
structure DisclosedStep where
  base : SlabCircuit.SlabCircuit
  kept : List (CallKind × List Family)
  deferred : List (List Family)
  bytes : ByteArray
  pubIo : List (BitVec 64)
  w : Nat → BitVec 64

def DisclosedStep.step (s : DisclosedStep) (co : Coprocessor) : DeferStep :=
  let bs := s.deferred.map (fun fs => CallBlock.mk co fs)
  let ks := s.kept.map typedBlock
  ⟨⟨s.base, ks ++ bs⟩, ks, bs, s.pubIo, s.w⟩

/-- Use the decoded key and the compiled checker on exactly the same bytes.
For this entry point the base has no lookup arenas. -/
def checkKept (s : DisclosedStep) : Bool :=
  let bs := toL s.bytes
  decide (SlabKey.decodeKey s.bytes = some (SlabKey.Circuit.key (typedCircuit s.base s.kept))) &&
    s.kept.all (fun x => programOk x.1) &&
    decide (s.base.shoutTables = [] ∧
      s.base.numWords + advLen (s.kept.map Prod.fst) (s.kept.map typedBlock) < 2 ^ 64 ∧
      bs.length < 2 ^ 64 - 1 ∧ s.pubIo.length < 2 ^ 32) &&
    checkSlcl (M ⟨bs, s.w, s.pubIo⟩) (UInt64.ofNat bs.length) (UInt64.ofNat s.pubIo.length)

theorem kept_of_check {s : DisclosedStep} (h : checkKept s = true) :
    (typedCircuit s.base s.kept).Sat s.pubIo s.w := by
  simp only [checkKept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨dec, ok⟩, none, adv, len, pub⟩, accepted⟩ := h
  exact ((checkSlcl_decoded_iff s.base s.kept dec ok s.pubIo s.w (by simp [none])
    adv len pub).mp accepted).1

def checkLinks (proj : BitVec 64 → BitVec 64) (T : Table) (w : Nat → BitVec 64) :
    Nat → List CallBlock → Bool
  | _, [] => true
  | first, b :: bs => checkLink proj T first b w && checkLinks proj T w (first + b.ports.length) bs

theorem linkedAll_of_checks {proj : BitVec 64 → BitVec 64} {T : Table} {w : Nat → BitVec 64}
    {first : Nat} {bs : List CallBlock} (h : checkLinks proj T w first bs = true) :
    LinkedAll proj T first bs w := by
  induction bs generalizing first with
  | nil => trivial
  | cons b bs ih =>
    simp only [checkLinks, Bool.and_eq_true] at h
    exact ⟨checkLink_sound h.1, ih h.2⟩

def checkSteps (co : Coprocessor) (proj : BitVec 64 → BitVec 64) (T : Table) :
    Nat → List DisclosedStep → Bool
  | _, [] => true
  | first, s :: ss =>
    checkKept s && checkLinks proj T s.w first (s.step co).deferred &&
    checkSteps co proj T (first + (s.step co).instances) ss

/-- No separate satisfaction or link hypotheses, including for kept calls. -/
theorem mainAll_of_checked_steps {co : Coprocessor} {proj : BitVec 64 → BitVec 64}
    {T : Table} {first : Nat} {ss : List DisclosedStep}
    (h : checkSteps co proj T first ss = true) :
    MainAll co proj T first (ss.map (fun s => s.step co)) := by
  induction ss generalizing first with
  | nil => trivial
  | cons s ss ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    have sat := kept_of_check h.1.1
    refine ⟨⟨rfl, ?_, sat.1, sat.2, linkedAll_of_checks h.1.2⟩, ih h.2⟩
    intro b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    rfl

/-- Each step keeps one identity call and defers another. Mutate the
second step's link, public pin, kept output or encoded circuit separately. -/
private def twoSteps (second : BitVec 64) (pin out : BitVec 64) (corrupt : Bool) : Bool :=
  let p : Arx.Prog 32 := ⟨1, [], [0]⟩
  let base : SlabCircuit.SlabCircuit := {numWords := 2, pubIoWords := [0], andRows := []}
  let kept := [(CallKind.arx 32 p, [Family.one [0] [1]])]
  let bs := encode (typedCircuit base kept)
  let a : DisclosedStep := ⟨base, kept, [[Family.one [0] [0]]], bs, [1], fun _ => 1⟩
  let b := { a with
    bytes := if corrupt then bs.push 0 else bs
    pubIo := [pin]
    w := fun i => if i = 0 then 2 else out }
  checkSteps (arxCo 32 p) (lowWord 32) [([1], [1]), ([second], [second])] 0 [a, b]

#guard twoSteps 2 2 2 false
#guard !twoSteps 1 2 2 false
#guard !twoSteps 2 1 2 false
#guard !twoSteps 2 2 3 false
#guard !twoSteps 2 2 2 true

#assert_std_axioms kept_of_check linkedAll_of_checks mainAll_of_checked_steps

end Disclosed

end Dsig.Compiler.SlabCall
