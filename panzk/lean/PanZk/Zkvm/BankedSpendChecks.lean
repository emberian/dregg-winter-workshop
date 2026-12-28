-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BankedSpendOpening
import PanZk.Zkvm.BankedSpendRows
import Dsig.Verifier.WordRowsCRunSound
import Dsig.Piop.BinaryRouter

/-! # The three quadratic tapes and the D12 spend extracted from one input

For each tape form its reference polynomial from the actual weight on
Boolean inputs and the selected table. The cube and terminal identities
are separate, deterministic checks. A disagreement is kept distinct
from a field draw hitting a false claim. No interactive count here
is a probability claim about the concrete transcript.
-/

namespace PanZk.Zkvm.BankedSpendReceiver

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist
open Dsig.Piop.CommRingOps (zero one)
open Dsig.Compiler.SlabCircuit (SlabAndRow)
open TransparentRun (Streams extAt)
open TransparentMachine (Child IsProof)
open TransparentHiding (Circuit)
open TransparentHidingOpeningSpec TransparentHidingSpec TransparentHidingSound
open TransparentVmSumcheck (roundCh)
open TransparentClosingTiling (prodL twVal)
open TransparentTables (eqTabL bitsV)
open Dsig.Spine (rlc batch_bad_challenges_le)
open Dsig.Verifier.WordRowsCRunSound (lin6 quint_count)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

variable {D pub ctx : List W} {c : Circuit} {child : Child} {S : Streams} {t : TableWords}

structure Quad where
  n : Nat
  ch : Nat → E
  msgs : List (E × E)
  claim : E
  expected : E
  coefficient : List E → E
  data : Nat → E
  bias : E
  terminal : E

namespace Quad

def point (q : Quad) := (List.range q.n).map q.ch
def prover (q : Quad) := TransparentClosingBatch.quadProver (F := bin192) q.claim q.msgs q.ch

/-- The inner sum has a constant at the all-ones address. Its
evaluation is the product of the coordinates times that constant. -/
def terms (q : Quad) : List (Term E) :=
  [(one, [Factor.full (fun i => q.coefficient ((bitsOf q.n i).map bitVal)), Factor.full q.data]),
   (q.bias, [Factor.full (fun i => if i+1 = 2^q.n then one else zero)])]

def agrees (q : Quad) : Bool :=
  decide (cubeSum q.terms q.n = q.expected ∧ evalMle q.terms q.point = q.terminal)

def pass (q : Quad) (P : List E → UniPoly E) (r : List E) :=
  decide (scRun P (fun _ => 2) [] q.claim r = some (evalMle q.terms r))


def RealEnd (q : Quad) : Prop :=
  q.terminal = mle q.data q.point * q.coefficient q.point + q.bias * prodL q.point

def weightTable (q : Quad) (i : Nat) := q.coefficient ((bitsOf q.n i).map bitVal)

private theorem last_mle {F : ChallengeField} : ∀ xs : List F.E,
    mle (fun j => if j+1 = 2^xs.length then one else zero) xs = prodL xs
  | [] => by simp [mle, foldAll, prodL]; rfl
  | x :: xs => by
    let v := fun i => if i+1 = 2^(xs.length+1) then (one : F.E) else zero
    let u := fun i => if i+1 = 2^xs.length then (one : F.E) else zero
    have eq : foldLow v x = fun i => CommRingOps.mul x (u i) := by
      funext i
      have e : 2*i+1 ≠ 2^(xs.length+1) := by rw [Nat.pow_succ]; omega
      have o : 2*i+1+1 = 2^(xs.length+1) ↔ i+1 = 2^xs.length := by rw [Nat.pow_succ]; omega
      simp only [foldLow, v, u, ite_eq_right e, o, LawfulCommRing.sub_zero, LawfulCommRing.zero_add]
    change mle (foldLow v x) xs = x * prodL xs
    rw [eq, mle_scale, show mle u xs = prodL xs from last_mle xs]
    rfl

theorem reference (q : Quad) (terminal : q.RealEnd)
    (coeff : mle q.weightTable q.point = q.coefficient q.point) :
    evalMle q.terms q.point = q.terminal := by
  have n : q.point.length = q.n := by simp [point]
  have bias := last_mle (F := bin192) q.point
  rw [n] at bias
  rw [terminal]
  change 1 * (mle q.weightTable q.point * (mle q.data q.point * 1)) +
    (q.bias * (mle (fun i => if i+1 = 2^q.n then one else zero) q.point * 1) + 0) = _
  rw [bias, coeff]
  grind

def Fault (q : Quad) : Prop :=
  q.claim ≠ q.expected ∧ q.RealEnd ∧
  ((q.agrees = false ∧ (cubeSum q.terms q.n ≠ q.expected ∨
     mle q.weightTable q.point ≠ q.coefficient q.point)) ∨
    (q.pass q.prover q.point = true ∧
      ∀ P, ((tuples bin192.elems q.n).filter (q.pass P)).length * 2^192 ≤
        (q.n * 2) * (2^192)^q.n))

private theorem valid (q : Quad) : TermsValid q.terms := by
  intro x hx f hf
  simp only [terms, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl <;> exact Factor.full_valid _
  · rw [List.mem_singleton.mp hf]; exact Factor.full_valid _

private theorem degree (q : Quad) : ∀ x ∈ q.terms, ∀ i, termDeg x i ≤ 2 := by
  intro x hx i
  simp only [terms, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;> simp [termDeg, Factor.full]

private theorem small (q : Quad) (P : List E → UniPoly E) (bad : q.claim ≠ cubeSum q.terms q.n) :
    ((tuples bin192.elems q.n).filter (q.pass P)).length * 2^192 ≤ (q.n * 2) * (2^192)^q.n := by
  have count := sumcheck_sound_terms bin192.elems bin192.nodup_elems q.n q.terms q.valid
    (fun _ => 2) q.degree P q.claim bad
  rw [bin192.length_elems, degSum_const _ 2 q.n 0 (fun _ _ => rfl)] at count
  exact count

/-- The interactive threshold is attainable. For a correct initial sum
the prover sending the true round polynomials passes at every point.
This prover need not be the replay of one fixed list of messages. -/
theorem count_iff (q : Quad) (size : q.n * 2 < 2^192) :
    (∃ P, (q.n * 2) * (2^192)^q.n <
      ((tuples bin192.elems q.n).filter (q.pass P)).length * 2^192) ↔
    q.claim = cubeSum q.terms q.n := by
  constructor
  · rintro ⟨P, many⟩
    exact Classical.byContradiction fun bad => Nat.not_le.mpr many (q.small P bad)
  intro start
  let P := fun pref : List E => roundPoly (foldTermsAll q.terms pref) (q.n - pref.length - 1)
  have all : ∀ rs ∈ tuples bin192.elems q.n, q.pass P rs = true := by
    intro rs hrs
    unfold pass
    rw [start]
    exact decide_eq_true (Dsig.Piop.Router.scRun_honest q.terms q.valid 2 q.degree rs q.n
      (Dsig.Spine.mem_tuples_length _ _ _ hrs))
  refine ⟨P, ?_⟩
  rw [List.filter_eq_self.mpr all, Dsig.Spine.length_tuples_eq, bin192.length_elems]
  change (q.n * 2) * (2^192)^q.n < (2^192)^q.n * 2^192
  rw [Nat.mul_comm ((2^192)^q.n)]
  exact Nat.mul_lt_mul_of_pos_right size (Nat.pow_pos (by decide))

theorem locate (q : Quad) (len : q.msgs.length = q.n)
    (ok : Dsig.Spine.Sumcheck.quadRounds q.ch 0 q.claim q.msgs = q.terminal) (bad : q.claim ≠ q.expected) :
    q.RealEnd → q.Fault := by
  intro real
  refine ⟨bad, real, ?_⟩
  cases h : q.agrees with
  | false =>
    refine .inl ⟨rfl, Classical.or_iff_not_imp_left.mpr fun start coeff => ?_⟩
    have ok : q.agrees = true := by
      unfold agrees
      exact decide_eq_true ⟨Classical.byContradiction start, q.reference real coeff⟩
    exact Bool.false_ne_true (h.symm.trans ok)
  | true =>
    obtain ⟨start, finish⟩ := of_decide_eq_true h
    have run := TransparentClosingBatch.scRun_quad (F := bin192) q.claim q.msgs q.ch q.point [] q.claim
      (by simp [point, len]) (by intro i hi; simp [point] at hi; simp [point, hi]) rfl
    rw [ok, ← finish] at run
    refine .inr ⟨decide_eq_true run, ?_⟩
    intro P
    exact q.small P (by rw [start]; exact bad)

end Quad

def sent (c : Circuit) (S : Streams) (t : TableWords) :=
  ((circuitRunAt c).claims S c.wiring).map fun x => x.2 (padsOfTable c.bank t)
def values (c : Circuit) (S : Streams) (t : TableWords) :=
  ((circuitRunAt c).claims S c.wiring).map fun x => mle (bits (readTrace t)) x.1

def closing (c : Circuit) (S : Streams) (t : TableWords) : Quad :=
  let R := circuitRunAt c
  let g := R.gamma S
  let k := fun z => foldQ g ((R.claims S c.wiring).map fun x => twVal x.1 z (some c.tiling))
  ⟨R.nc, roundCh S (R.b + 1), quadPadded S (R.msgs c.wiring) R.o R.nc (padsOfTable c.bank t),
   foldQ g (sent c S t), foldQ g (values c S t), k,
   fun i => Dsig.Spine.committedBitTable t (codePointL 6 (Dsig.Spine.lsbBits R.nc i)), 0,
   k (R.point S) * R.value S c.wiring⟩

def BatchFault (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let A := sent c S t
  let B := values c S t
  let g := (circuitRunAt c).gamma S
  A ≠ B ∧ ((rlc g B = rlc g A ∧
    (bin192.elems.filter fun x => decide (rlc x B = rlc x A)).length ≤ 1) ∨
    (closing c S t).Fault)

theorem Registered.dims (reg : Registered D c child) (S : Streams) (t : TableWords) (pub : List W) :
    c.prod.count = 11198 ∧ c.linear.count = 1022 ∧ c.wiring.bitVars = 20 ∧
    c.wiring.blocks = [(0,20)] ∧ (circuitRunAt c).wire.blocks = 1 ∧
    (circuitRunAt c).word.n = 20 ∧ (closing c S t).n = 21 ∧
    (sent c S t).length = 2 ∧ (checks c S pub t).length = 7 := by
  have p := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, _, _, l, n⟩, wire⟩, _⟩, _⟩, _⟩, _⟩ := p
  simp only [wireOk, Bool.and_eq_true, beq_iff_eq] at wire
  have bv := wire.1.1.1.1.1.1.1.1
  have blocks := wire.1.2
  refine ⟨n,l,bv,blocks,?_,?_,?_,?_,?_⟩
  · simp [circuitRunAt, runAt, blocks]
  · exact bv
  · simp [closing, circuitRunAt, runAt, reg.shape, opening]
  · simp [sent, RunAt.claims, WireAt.out, blockOut_length, WireAt.shares, circuitRunAt, runAt, blocks]
  · simp [checks, RunAt.queries, WordAt.queries, WireAt.out, blockOut_length,
      WireAt.shares, circuitRunAt, runAt, blocks]

private theorem end_eq {F : ChallengeField} {x y z : F.E} (eq : x = y) (u : F.E) :
    z * y = x * z + 0 * u := by grind

theorem Registered.batch (reg : Registered D c child) (ok : Unmasked c S pub t)
    (op : Opens c S t) (bad : ¬ ClaimsTrue c S t) : BatchFault c S t := by
  have ne : sent c S t ≠ values c S t := fun eq => bad fun x hx => (List.map_inj_left.mp eq x hx).symm
  let g := (circuitRunAt c).gamma S
  refine ⟨ne, ?_⟩
  by_cases eq : rlc g (values c S t) = rlc g (sent c S t)
  · have bound := batch_bad_challenges_le _ _ (by simp [sent, values]) ne
      bin192.elems bin192.nodup_elems
    rw [(reg.dims S t pub).2.2.2.2.2.2.2.1] at bound
    exact .inl ⟨eq, bound⟩
  · refine .inr (Quad.locate _ (by simp [closing, quadPadded]) ok.batch ?_
      (end_eq (F := bin192) (reg.closing_value op) _))
    dsimp only [closing]
    rw [foldQ_rlc, foldQ_rlc]
    exact Ne.symm eq

def initial (c : Circuit) (S : Streams) (t : TableWords) (g : E) :=
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  lin6 (a.av S m) (a.bv S m) (a.cv S m) zero zero zero g

def wanted (c : Circuit) (S : Streams) (t : TableWords) (g : E) :=
  let a := (circuitRunAt c).word
  let w := readTrace t
  lin6 (side w SlabAndRow.a (a.r S)) (side w SlabAndRow.b (a.r S)) (side w SlabAndRow.c (a.r S))
    zero zero (mle (defects 10 (linears spend) w) (a.u S)) g

def inner (c : Circuit) (S : Streams) (t : TableWords) : Quad :=
  let a := (circuitRunAt c).word
  let g := a.gamma S
  let m := padsOfTable c.bank t
  let k := fun (z : List E) =>
    let eq := eqTabL (F := bin192) (z.drop 6)
    weightVal c.prod (a.r S) z eq g (g*g) +
      if c.linear.count = 0 then 0 else g*(g*g) * weightVal c.linear (a.u S) z eq g (g*g)
  let bias := a.konst S c.prod c.linear
  ⟨a.n, roundCh S a.b3, quadPadded S (a.fin + bin192.words * 3) (a.slot + 3) a.n m,
   a.av S m + a.bv S m * g + a.cv S m * (g*g), wanted c S t g,
   k, bits (readTrace t), bias, a.v S m * a.weight S c.prod c.linear + bias * prodL (a.rho S)⟩

def InnerFault (c : Circuit) (S : Streams) (t : TableWords) : Prop :=
  let a := (circuitRunAt c).word
  ¬ SidesTrue c S t ∧
    ((wanted c S t (a.gamma S) = initial c S t (a.gamma S) ∧
      (bin192.elems.filter fun x => decide (wanted c S t x = initial c S t x)).length ≤ 5) ∨
      (inner c S t).Fault)

private theorem moveRight {F : ChallengeField} (x y z : F.E) (h : x + y = z) : x = z + y := by
  grind

private theorem shareEq {F : ChallengeField} (x y : F.E) (h : x + y = 0) : x = y := by
  grind

private theorem shareNe {F : ChallengeField} (x y z : F.E) (h : x + y = 0) (hz : z ≠ 0) :
    y ≠ x + z := by grind

private theorem inner_start (c : Circuit) (S : Streams) (t : TableWords) :
    (inner c S t).claim = initial c S t ((circuitRunAt c).word.gamma S) := by
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  let g := a.gamma S
  change a.av S m + a.bv S m * g + a.cv S m * (g*g) =
    a.av S m + g * a.bv S m + g*g * a.cv S m + g*g*g * (0 + g*0 + g*g*0)
  grind

theorem inner_bad (ok : Unmasked c S pub t) (claims : ClaimsTrue c S t)
    (bad : ¬ SidesTrue c S t) : InnerFault c S t := by
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  let g := a.gamma S
  refine ⟨bad, ?_⟩
  by_cases eq : wanted c S t g = initial c S t g
  · refine .inl ⟨eq, ?_⟩
    unfold wanted initial
    refine quint_count bin192.elems bin192.nodup_elems _ _ _ _ _ _ _ _ _ _ _ _ ?_
    exact fun h => bad ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  · have start := inner_start c S t
    refine .inr (Quad.locate _ (by simp [inner, quadPadded]) ?_ (by rw [start]; exact Ne.symm eq) ?_)
    · exact moveRight (F := bin192) _ _ _ ok.inner
    · have v : mle (bits (readTrace t)) (a.rho S) = a.v S m := claims _ List.mem_cons_self
      change a.v S m * a.weight S c.prod c.linear + a.konst S c.prod c.linear * prodL (a.rho S) =
        mle (bits (readTrace t)) (a.rho S) * a.weight S c.prod c.linear +
          a.konst S c.prod c.linear * prodL (a.rho S)
      rw [v]

/-! ## Reading the three positive conclusions

A hit refers to the test on the fixed prefix, at the actual draw.
Only the scalar is varied. In particular the messages and pads in
these tests are never regenerated at a new challenge. -/

def SparseHit (n : Nat) (x : E) (test : E → Bool) : Prop :=
  test x = true ∧ (bin192.elems.filter test).length ≤ n

theorem Registered.unmasked (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (op : Opens c S t)
    (draw : ¬ SparseHit 6 ((circuitRunAt c).lambda S) (fun x => decide (foldQ x (checks c S pub t) = 0))) :
    Unmasked c S pub t := by
  apply (reg.unmask hv len rep op).resolve_right
  intro bad
  have count := bad_fold_count bad
  rw [(reg.dims S t pub).2.2.2.2.2.2.2.2] at count
  exact draw ⟨decide_eq_true bad.2, count⟩

theorem Registered.claims (reg : Registered D c child) (ok : Unmasked c S pub t)
    (op : Opens c S t)
    (draw : ¬ SparseHit 1 ((circuitRunAt c).gamma S)
      (fun x => decide (rlc x (values c S t) = rlc x (sent c S t))))
    (tape : ¬ (closing c S t).Fault) : ClaimsTrue c S t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, hit | fault⟩ := reg.batch ok op bad
  · exact draw ⟨decide_eq_true hit.1, hit.2⟩
  · exact tape fault

theorem sides (ok : Unmasked c S pub t) (claims : ClaimsTrue c S t)
    (draw : ¬ SparseHit 5 ((circuitRunAt c).word.gamma S) (fun x => decide (wanted c S t x = initial c S t x)))
    (tape : ¬ (inner c S t).Fault) : SidesTrue c S t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, hit | fault⟩ := inner_bad ok claims bad
  · exact draw ⟨decide_eq_true hit.1, hit.2⟩
  · exact tape fault

/-- A finite certificate for excluding a sparse hit. The replay
supplies the remaining point if the observed test passes. -/
def extraPoints (n : Nat) (x : E) (test : E → Bool) (xs : List E) : Bool :=
  decide (xs.length = n ∧ (x :: xs).Nodup) && xs.all test

theorem extraPoints_sound {n : Nat} {x : E} {test : E → Bool} {xs : List E}
    (ok : extraPoints n x test xs = true) : ¬ SparseHit n x test := by
  simp only [extraPoints, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  rintro ⟨hit, small⟩
  have sub : x :: xs ⊆ bin192.elems.filter test := by
    intro y hy
    refine List.mem_filter.mpr ⟨bin192.mem_elems _, ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact hit
    · exact ok.2 y h
  have le := Nat.le_trans (ok.1.2.length_le_of_subset sub) small
  rw [List.length_cons, ok.1.1] at le
  exact Nat.not_succ_le_self n le

#tooth repeated_draw :
    ∀ {n : Nat} {x : E} {test : E → Bool} {xs : List E},
      x ∈ xs → extraPoints n x test xs = false := by
  intro n x test xs again
  simp [extraPoints, List.nodup_cons, again]

#tooth failed_point :
    ∀ {n : Nat} {x y : E} {test : E → Bool} {xs : List E},
      y ∈ xs → test y = false → extraPoints n x test xs = false := by
  intro n x y test xs hy miss
  have bad : xs.all test = false := Bool.eq_false_iff.mpr fun ok =>
    Bool.false_ne_true (miss.symm.trans (List.all_eq_true.mp ok y hy))
  simp [extraPoints, bad]

/-- Sufficient interactive evidence for a quadratic tape. The
strategy is for this starting claim and reference polynomial.
A passing replay does not by itself supply a strategy with this count. -/
theorem Quad.of_count (q : Quad) (ref : q.agrees = true)
    (P : List E → UniPoly E)
    (many : (q.n * 2) * (2^192)^q.n <
      ((tuples bin192.elems q.n).filter (q.pass P)).length * 2^192) :
    ¬ q.Fault := by
  rintro ⟨_, _, ⟨disagree, _⟩ | ⟨_, small⟩⟩
  · exact Bool.false_ne_true (disagree.symm.trans ref)
  · exact Nat.not_le.mpr many (small P)

private theorem not_sparse {x : E} {n : Nat} {test : E → Bool}
    (lt : n < 2^192) (all : ∀ y, test y = true) : ¬ SparseHit n x test := by
  rintro ⟨_, h⟩
  rw [List.filter_eq_self.mpr (fun y _ => all y), bin192.length_elems] at h
  exact Nat.not_le.mpr lt h

private theorem fold_zero {F : ChallengeField} (x : F.E) (qs : List F.E)
    (h : ∀ y ∈ qs, y = 0) : foldQ x qs = 0 := by
  induction qs with
  | nil => rfl
  | cons a qs ih =>
    rw [foldQ, h _ List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    grind

private theorem matched (h : SidesTrue c S t) (g : E) :
    wanted c S t g = initial c S t g := by
  dsimp only [wanted, initial]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The same transcript and opened table run through all three
reductions. Each short circuit records exactly the original fault
and its evidence, including the bound for the observed hit. -/
theorem Registered.reductions (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (op : Opens c S t) :
    (BadFold c S pub t ∧
      (bin192.elems.filter (fun x => decide (foldQ x (checks c S pub t) = 0))).length ≤ 6) ∨
    (Unmasked c S pub t ∧ (BatchFault c S t ∨
      (ClaimsTrue c S t ∧ (InnerFault c S t ∨ SidesTrue c S t)))) := by
  let R := circuitRunAt c
  by_cases fold : SparseHit 6 (R.lambda S) (fun x => decide (foldQ x (checks c S pub t) = 0))
  · refine .inl ⟨⟨?_, of_decide_eq_true fold.1⟩, fold.2⟩
    apply Classical.byContradiction
    intro none
    refine not_sparse (by decide : 6 < 2^192) ?_ fold
    intro x
    exact decide_eq_true (fold_zero (F := bin192) x (checks c S pub t) fun y hy =>
      Classical.byContradiction fun ne => none ⟨y,hy,ne⟩)
  have ok := reg.unmasked hv len rep op fold
  refine .inr ⟨ok, ?_⟩
  by_cases batch : SparseHit 1 (R.gamma S) (fun x => decide (rlc x (values c S t) = rlc x (sent c S t)))
  · refine .inl ⟨?_, .inl ⟨of_decide_eq_true batch.1, batch.2⟩⟩
    intro same
    refine not_sparse (by decide : 1 < 2^192) ?_ batch
    intro x
    exact decide_eq_true (by rw [same])
  by_cases close : (closing c S t).Fault
  · refine .inl ⟨?_, .inr close⟩
    intro same
    exact close.1 (congrArg (foldQ (R.gamma S)) same)
  have truth := reg.claims ok op batch close
  refine .inr ⟨truth, ?_⟩
  by_cases mix : SparseHit 5 (R.word.gamma S) (fun x => decide (wanted c S t x = initial c S t x))
  · refine .inl ⟨?_, .inl ⟨of_decide_eq_true mix.1, mix.2⟩⟩
    intro same
    refine not_sparse (by decide : 5 < 2^192) ?_ mix
    exact fun x => decide_eq_true (matched same x)
  by_cases tape : (inner c S t).Fault
  · exact .inl ⟨fun same => tape.1 ((inner_start c S t).trans (matched same _).symm), .inr tape⟩
  exact .inr (sides ok truth mix tape)

/-- A nonzero linear sample on the checked table rules out the
positive branch even when the submitted stream is a proof. The
fault must occur by the inner reduction, before the cubic or wiring
reduction could account for a failed row. -/
theorem failed_linear (key : register D c = some child) (hp : IsProof child S)
    (out : TransparentMachine.statedWords child S = (pub ++ ctx).map BitVec.toNat)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (table : checkTable c S t = true)
    (bad : mle (defects 10 (linears spend) (readTrace t)) ((circuitRunAt c).word.u S) ≠ zero) :
    (BadFold c S pub t ∧
      (bin192.elems.filter fun x => decide (foldQ x (checks c S pub t) = 0)).length ≤ 6) ∨
    (Unmasked c S pub t ∧ (BatchFault c S t ∨ (ClaimsTrue c S t ∧ InnerFault c S t))) := by
  have reg := registered_of_register key
  have hv := hiding_isProof_verified c plan child reg.hc reg.wf reg.sh S hp
  rw [out] at hv
  rcases reg.reductions hv len rep (reg.opens hv table) with fold | ⟨ok, rest⟩
  · exact .inl fold
  refine .inr ⟨ok, rest.imp_right fun ⟨truth, tail⟩ => ?_⟩
  exact ⟨truth, tail.resolve_right fun sides => bad sides.2.2.2⟩

def wiring (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Quad :=
  let a := (circuitRunAt c).wire
  let m := padsOfTable c.bank t
  let r := a.r S
  let v := wireTarget c.wiring c.runs r (publicBits pub)
  let k := wireWeight c.wiring r
  let x := a.sums + bin192.words
  let z := (List.range 20).map (roundCh (F := bin192) S a.b1)
  ⟨20, roundCh S a.b1, quadPadded S x (a.base+1) 20 m,
    extAt S 0 a.sums + m a.base, v + mle (mismatch pub (readTrace t)) r, k, bits (readTrace t), 0,
    (extAt S 0 (x + 2*bin192.words*20) + m (a.base+1+2*20)) * k z⟩

theorem Registered.wiring_bad (reg : Registered D c child) (ok : Unmasked c S pub t)
    (claims : ClaimsTrue c S t)
    (bad : mle (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) ≠ zero) :
    (wiring c S pub t).Fault := by
  obtain ⟨_,_,bv,blocks,num,_⟩ := reg.dims S t pub
  have val := ok.shares
  have final := ok.blocks
  unfold ClaimsTrue RunAt.claims at claims
  simp only [WireAt.out, blocks, WireAt.shares, num, List.range_one, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_left, blockOut, bv, Nat.sub_self,
    List.mem_singleton, forall_eq, List.foldl_cons, List.foldl_nil, Nat.mul_one, Nat.mul_zero,
    Nat.add_zero, bitsV, List.range_zero, List.append_nil] at val final claims
  refine Quad.locate _ (by simp [wiring, quadPadded]) ?_ ?_ ?_
  · exact shareEq (F := bin192) _ _ final
  · exact shareNe (F := bin192) _ _ _ val bad
  · have wire := claims _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have formula {F : ChallengeField} (x y z u : F.E) (eq : x = y) :
        y * z = x * z + 0 * u := by grind
    exact formula (F := bin192) _ _ _ _ wire

def Root (n : Nat) (f : Nat → E) (z : List E) : Prop :=
  Miss f z ∧ z.length = n ∧
    ((tuples bin192.elems n).filter fun r => decide (mle f r = zero)).length * 2^192 ≤
      n * (2^192)^n

theorem root_of_miss {n : Nat} {f : Nat → E} {z : List E} (len : z.length = n)
    (h : Miss f z) : Root n f z := by
  subst n
  exact ⟨h, rfl, miss_count h⟩

inductive Located (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Prop where
  | seal : ProductGuess c S t → Located c S pub t
  | batch : BatchFault c S t → Located c S pub t
  | inner : ClaimsTrue c S t → InnerFault c S t → Located c S pub t
  | outer : SidesTrue c S t → CubicHit c S t → Located c S pub t
  | wire : ClaimsTrue c S t → (wiring c S pub t).Fault → Located c S pub t
  | productRoot : Root 20 (defects 14 (products spend) (readTrace t)) ((circuitRunAt c).word.tau S) →
      Located c S pub t
  | linearRoot : Root 16 (defects 10 (linears spend) (readTrace t)) ((circuitRunAt c).word.u S) →
      Located c S pub t
  | wireRoot : Root 12 (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) →
      Located c S pub t

theorem Registered.located (reg : Registered D c child) (ok : Unmasked c S pub t)
    (op : Opens c S t) (ev : Event c S pub t) : Located c S pub t := by
  obtain ⟨np,nl,nw⟩ := reg.draw_lengths S
  cases ev with
  | «seal» h => exact .seal h
  | batch bad => exact .batch (reg.batch ok op bad)
  | inner h bad => exact .inner h (inner_bad ok h bad)
  | outer h ab bad => exact .outer h (reg.cubic ok h ab bad)
  | wiring h bad => exact .wire h (reg.wiring_bad ok h bad)
  | productRoot h => exact .productRoot (root_of_miss np h)
  | linearRoot h => exact .linearRoot (root_of_miss nl h)
  | wireRoot h => exact .wireRoot (root_of_miss nw h)

/-- Negative controls at a checked opening. Each comparison only uses
the preceding reductions. The auxiliary scalar can be any field element
where the two fixed polynomials disagree. -/
theorem replay_disputes (key : register D c = some child) (hp : IsProof child S)
    (out : TransparentMachine.statedWords child S = (pub ++ ctx).map BitVec.toNat)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (table : checkTable c S t = true)
    (foldPts : List E) (fold : extraPoints 6 ((circuitRunAt c).lambda S)
      (fun x => decide (foldQ x (checks c S pub t) = 0)) foldPts = true) :
    let a := (circuitRunAt c).word
    let m := padsOfTable c.bank t
    (a.av S m * a.bv S m ≠ a.ab S m → Located c S pub t) ∧
    (∀ x, rlc x (values c S t) ≠ rlc x (sent c S t) → BatchFault c S t) ∧
    (∀ bs, extraPoints 1 ((circuitRunAt c).gamma S)
      (fun x => decide (rlc x (values c S t) = rlc x (sent c S t))) bs = true →
      ¬ (closing c S t).Fault → ∀ x, wanted c S t x ≠ initial c S t x → InnerFault c S t) := by
  intro a m
  have reg := registered_of_register key
  have hv := hiding_isProof_verified c plan child reg.hc reg.wf reg.sh S hp
  rw [out] at hv
  have op := reg.opens hv table
  have ok := reg.unmasked hv len rep op (extraPoints_sound fold)
  refine ⟨fun ne => reg.located ok op (.seal ⟨ne, fun _ hx =>
    (product_or_guess (F := bin192) ok.product hx).resolve_left ne⟩), ?_, ?_⟩
  · intro x ne
    apply reg.batch ok op
    intro truth
    exact ne (congrArg (rlc x) (List.map_inj_left.mpr truth))
  · intro bs batch close x ne
    exact inner_bad ok (reg.claims ok op (extraPoints_sound batch) close)
      (fun same => ne (matched same x))

/-- A sufficient certificate for the positive branch on the registered
child's own proof streams. Extra evaluations use the fixed polynomials.
The strategy counts are interactive hypotheses. The last two implications
locate any remaining nonzero product and wiring samples. -/
theorem replay_of_counts (key : register D c = some child) (hp : IsProof child S)
    (out : TransparentMachine.statedWords child S = (pub ++ ctx).map BitVec.toNat)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (table : checkTable c S t = true)
    (foldPts batchPts innerPts : List E)
    (fold : extraPoints 6 ((circuitRunAt c).lambda S)
      (fun x => decide (foldQ x (checks c S pub t) = 0)) foldPts = true)
    (batch : extraPoints 1 ((circuitRunAt c).gamma S)
      (fun x => decide (rlc x (values c S t) = rlc x (sent c S t))) batchPts = true)
    (mix : extraPoints 5 ((circuitRunAt c).word.gamma S)
      (fun x => decide (wanted c S t x = initial c S t x)) innerPts = true)
    (ref : (closing c S t).agrees = true ∧ (inner c S t).agrees = true)
    (P Q : List E → UniPoly E)
    (close : let q := closing c S t
             (q.n * 2) * (2^192)^q.n < ((tuples bin192.elems q.n).filter (q.pass P)).length * 2^192)
    (rows : let q := inner c S t
            (q.n * 2) * (2^192)^q.n < ((tuples bin192.elems q.n).filter (q.pass Q)).length * 2^192) :
    (∀ j (hj : j < pub.length), S 0 ((circuitRunAt c).wire.a + 14 + j) = pub[j]) ∧
    Canopy c S ∧ Opens c S t ∧ Unmasked c S pub t ∧ ClaimsTrue c S t ∧ SidesTrue c S t ∧
    (mle (defects 14 (products spend) (readTrace t)) ((circuitRunAt c).word.tau S) ≠ zero →
      ProductGuess c S t ∨ CubicHit c S t) ∧
    (mle (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) ≠ zero →
      (wiring c S pub t).Fault) := by
  have reg := registered_of_register key
  have hv := hiding_isProof_verified c plan child reg.hc reg.wf reg.sh S hp
  rw [out] at hv
  have op := reg.opens hv table
  have ok := reg.unmasked hv len rep op (extraPoints_sound fold)
  have truth := reg.claims ok op (extraPoints_sound batch) (Quad.of_count _ ref.1 P close)
  have values := sides ok truth (extraPoints_sound mix) (Quad.of_count _ ref.2 Q rows)
  refine ⟨reg.wiring_words hp hv len rep, reg.canopy hv, op, ok, truth, values,
    ?_, fun bad => reg.wiring_bad ok truth bad⟩
  intro bad
  let a := (circuitRunAt c).word
  let m := padsOfTable c.bank t
  by_cases ab : a.av S m * a.bv S m = a.ab S m
  · exact .inr (reg.cubic ok values ab bad)
  · exact .inl ⟨ab, fun _ hx => (product_or_guess (F := bin192) ok.product hx).resolve_left ab⟩

/-- An independent executable check on the supplied table, split as
in registration. No transcript or challenge enters this check. -/
def checkRows (pub : List W) (t : TableWords) : Bool :=
  let w := readTrace t
  decide (pub = (List.range 37).map w) &&
    (products spend).all (fun x => MosaicVkRegistry.checkAndRow x.2 w) &&
    (linears spend).all (fun x => MosaicVkRegistry.checkAndRow x.2 w)

theorem Registered.rows_iff (reg : Registered D c child) (pub : List W) (t : TableWords) :
    checkRows pub t = true ↔ spend.Sat pub (readTrace t) := by
  have h := reg.checked
  simp only [pins, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, io, mul, reads, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [Dsig.Compiler.SlabGadgets.sat_iff_pubIo, io, mul, reads, split_iff]
  simp [checkRows, MosaicVkRegistry.checkAndRow, SlabAndRow.Sat, and_assoc]

def FixedFault (c : Circuit) (S : Streams) (pub : List W) (t : TableWords) : Prop :=
  OpeningFault c S t ∨
    (Opens c S t ∧ checkRows pub t = false ∧ RowBound pub (readTrace t) ∧
      ((BadFold c S pub t ∧
        (bin192.elems.filter fun a => decide (foldQ a (checks c S pub t) = 0)).length ≤ 6) ∨
       (Unmasked c S pub t ∧ Located c S pub t)))

/-- The fixed table is supplied externally. The verifier alone does
not select a table or certify the sampling of the challenges. -/
theorem Registered.fixed (reg : Registered D c child)
    (hv : HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S)
    (len : pub.length = 37) (rep : ctx = pub.drop 33) (t : TableWords) :
    Canopy c S ∧ OpeningCount c S ∧ ((Opens c S t ∧ spend.Sat pub (readTrace t)) ∨ FixedFault c S pub t) := by
  refine ⟨reg.canopy hv, reg.opening_count hv, ?_⟩
  rcases reg.opening_or_fault hv t with op | bad
  · cases h : checkRows pub t with
    | true => exact .inl ⟨op, (reg.rows_iff pub t).mp h⟩
    | false =>
      have bad : ¬ spend.Sat pub (readTrace t) :=
        fun sat => Bool.false_ne_true (h.symm.trans ((reg.rows_iff pub t).mpr sat))
      refine .inr (.inr ⟨op, h, reg.row_bound len bad, ?_⟩)
      rcases reg.reductions hv len rep op with fold | ⟨ok, step⟩
      · exact .inl fold
      refine .inr ⟨ok, ?_⟩
      rcases step with batch | ⟨truth, late⟩
      · exact .batch batch
      rcases late with fault | sides
      · exact .inner truth fault
      apply Classical.byContradiction
      intro no
      let a := (circuitRunAt c).word
      let m := padsOfTable c.bank t
      have ab : a.av S m * a.bv S m = a.ab S m := Classical.byContradiction fun ne =>
        no (.seal ⟨ne, fun _ hx => (product_or_guess (F := bin192) ok.product hx).resolve_left ne⟩)
      have outer : mle (defects 14 (products spend) (readTrace t)) (a.tau S) = zero :=
        Classical.byContradiction fun ne => no (.outer sides (reg.cubic ok sides ab ne))
      have wire : mle (mismatch pub (readTrace t)) ((circuitRunAt c).wire.r S) = zero :=
        Classical.byContradiction fun ne => no (.wire truth (reg.wiring_bad ok truth ne))
      obtain ⟨np,nl,nw⟩ := reg.draw_lengths S
      apply bad
      apply reg.of_tests _ len
      · rw [← np]
        exact fun nz => no (.productRoot (root_of_miss np ⟨nz, outer⟩))
      · rw [← nl]
        exact fun nz => no (.linearRoot (root_of_miss nl ⟨nz, sides.2.2.2⟩))
      · rw [← nw]
        exact fun nz => no (.wireRoot (root_of_miss nw ⟨nz, wire⟩))
  · exact .inr (.inl bad)

#tooth wrong_public :
    ∀ {pub : List W} {t : TableWords}, pub ≠ (List.range 37).map (readTrace t) →
      checkRows pub t = false := by
  intro pub t bad
  simp [checkRows, bad]

open SemVmRegionsEmit SemVmRefine TransparentRun
open TransparentMachine (Heap Ran IsMachine word nameOf readBy returnedWords)
open TransparentDuplex (realSponge)

/-- The installed region supplies the replay, unmodified public words
and counts on that same replay for any root-indexed input. -/
theorem machine_fixed (reg : register D c = some child)
    {b : SemBook} (hb : IsMachine b) {heap : Heap} {dom : UInt8} {main : Nat}
    (lo : main < 274877906944) (even : 2 ∣ main) {r : SRec}
    (run : Ran b heap (realSponge 12 dom) 0 0 main [] r)
    (name : ∀ i < 4, word heap (2 * (main + r.ret.toNat) + i) = (nameOf 12 D).getD i 0#64)
    (out : returnedWords child heap main r = (pub ++ ctx).map BitVec.toNat)
    (hlen : pub.length = 37) (repeatCtx : ctx = pub.drop 33)
    (input : Dsig.Spine.BinPcsVerify.Bytes → TableWords) :
    (readBy heap main ≠ D ∧ nameOf 12 (readBy heap main) = nameOf 12 D) ∨
    ∃ S : Streams, IsProof child S ∧ HidingVerified c plan ((pub ++ ctx).map BitVec.toNat) S ∧
      (∀ j (hj : j < pub.length), S 0 ((circuitRunAt c).wire.a + 14 + j) = pub[j]) ∧
      ((∃ w, spend.Sat pub w) ∨ (¬ ∃ t, Opens c S t) ∨
        ((∃ t, Opens c S t) ∧ Failure c S pub)) ∧
      Canopy c S ∧ OpeningCount c S ∧
      let t := input (inputRoot c S)
      ((Opens c S t ∧ spend.Sat pub (readTrace t)) ∨ FixedFault c S pub t) := by
  rcases machine reg hb lo even run name out hlen repeatCtx with clash | ⟨s,hp,hv,wire,old⟩
  · exact .inl clash
  · exact .inr ⟨s,hp,hv,wire,old,(registered_of_register reg).fixed hv hlen repeatCtx _⟩

/-- An honest wallet copy passes the split check with arbitrary other
words in the commitment. It fails for every different public input. -/
theorem Registered.honest_rows (reg : Registered D c child)
    {w : Trace} (h : prepare w = some (pub,ctx)) (other : TableWords) :
    let t := writeTrace (walletTrace w) other
    checkRows pub t = true ∧ ∀ alt, alt ≠ pub → checkRows alt t = false := by
  intro t
  have ok : checkRows pub t = true := (reg.rows_iff _ _).mpr (reg.honest h other).2.2
  refine ⟨ok, ?_⟩
  intro alt ne
  have same := ok
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at same
  exact wrong_public (fun e => ne (e.trans same.1.1.symm))

#assert_std_axioms Quad.reference Quad.count_iff Quad.locate Registered.dims Registered.batch inner_bad Registered.wiring_bad
  Registered.unmasked Registered.claims sides extraPoints_sound repeated_draw failed_point Quad.of_count
  replay_disputes replay_of_counts
  Registered.reductions failed_linear root_of_miss Registered.located Registered.rows_iff Registered.fixed
  wrong_public machine_fixed Registered.honest_rows

end PanZk.Zkvm.BankedSpendReceiver
