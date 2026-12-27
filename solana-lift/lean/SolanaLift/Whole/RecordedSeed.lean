-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedPoint
import SolanaLift.Whole.RecordedFactors

/-!
# The initial factors of the emitted weight

The arithmetic begins with the multilinear extension of the first
out-of-domain evaluation. Each factor depends on one opening variable
and a successive square of the first challenge. The room of each
coordinate, the temporary pairs and the multiplication inputs come
from the actual steps. The seven products and the batches follow them.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open Sections (weightAddr)

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

private theorem inputs_append (E : Env) (I : Bytes) (w : Nat) (xs ys : List Step) (s : VSt) :
    inputs E I w (xs ++ ys) s = inputs E I w xs s ++ inputs E I w ys (afterSteps E I s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    simp only [List.cons_append, inputs, ih, afterSteps, List.foldl_cons]
    split <;> rfl

private theorem inputs_away (E : Env) (I : Bytes) (w : Nat) (st : Step) (xs : List Step) (s : VSt)
    (h : ClosingFrame.flat 0 w st = true) :
    inputs E I w (st :: xs) s = inputs E I w xs (Step.val1 E I st s) := by
  rw [inputs, ite_eq_left h]

private theorem inputs_seed (E : Env) (I : Bytes) (w a : Nat) (xs : List Step) (s : VSt) :
    inputs E I w (.copy w a :: xs) s =
      (.seed, s.val a) :: inputs E I w xs (Step.val1 E I (.copy w a) s) := by
  have neg : ClosingFrame.flat 0 w (.copy w a) ≠ true := by
    intro h
    simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  rw [inputs, ite_eq_right neg, read, ite_eq_left rfl]
  rfl

private theorem inputs_factor (E : Env) (I : Bytes) (w b : Nat) (xs : List Step) (s : VSt) :
    inputs E I w (.op .mul w w b :: xs) s =
      (.factor, s.val b) :: inputs E I w xs (Step.val1 E I (.op .mul w w b) s) := by
  have neg : ClosingFrame.flat 0 w (.op .mul w w b) ≠ true := by
    intro h
    simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  rw [inputs, ite_eq_right neg, read, ite_eq_left ⟨rfl, rfl⟩]
  rfl

private def pairs (x b : Nat) : Nat → List Step
  | 0 => []
  | n+1 => pairs x b n ++
    [.op .sub (b + 48*n) cellsN (x + 24*n), .op .sub (b + 48*n + 24) (x + 24*n) (b + 48*n)]

private def paired (s : VSt) (b : Nat) (xs : List Ext) : Prop :=
  ∀ i, ∀ hi : i < xs.length,
    s.elts (b + 48*i) = some (CommRingOps.sub one xs[i]) ∧
    s.elts (b + 48*i + 24) = some (CommRingOps.sub xs[i] (CommRingOps.sub one xs[i]))

private theorem form_pairs (E : Env) (I : Bytes) (s : VSt) (x b : Nat) (xs : List Ext)
    (low : cellsN + 24 ≤ b) (fit : x + 24 * xs.length ≤ b)
    (unit : s.elts cellsN = some one)
    (coords : ∀ i, ∀ hi : i < xs.length, s.elts (x + 24*i) = some xs[i])
    (n : Nat) (hn : n ≤ xs.length) :
    let t := afterSteps E I s (pairs x b n)
    (∀ z, z + 24 ≤ b → t.elts z = s.elts z) ∧
    ∀ i, i < n → ∀ _ : i < xs.length,
      t.elts (b + 48*i) = some (CommRingOps.sub one xs[i]) ∧
      t.elts (b + 48*i + 24) = some (CommRingOps.sub xs[i] (CommRingOps.sub one xs[i])) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    let t := afterSteps E I s (pairs x b n)
    obtain ⟨keep, val⟩ := ih (by omega)
    have a : t.elts cellsN = some one := (keep cellsN low).trans unit
    have k : t.elts (x + 24*n) = some xs[n] := (keep _ (by omega)).trans (coords _ hn)
    let d := b + 48*n
    let u := Step.val1 E I (.op .sub d cellsN (x + 24*n)) t
    have past (i : Nat) (h : i + 24 ≤ d) : u.elts i = t.elts i := VSt.put_far _ _ (.inl h)
    have now : u.elts d = some (CommRingOps.sub one xs[n]) := by
      simp only [u, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ a, VSt.val_of _ k]
    let v := Step.val1 E I (.op .sub (d + 24) (x + 24*n) d) u
    have saved (i : Nat) (h : i + 24 ≤ d + 24) : v.elts i = u.elts i := VSt.put_far _ _ (.inl h)
    have tail : v.elts (d + 24) = some (CommRingOps.sub xs[n] (CommRingOps.sub one xs[n])) := by
      have m := (past (x + 24*n) (by unfold d; omega)).trans k
      simp only [v, Step.val1, FOp.val, VSt.put_self, VSt.val_of _ now, VSt.val_of _ m]
    have eq : afterSteps E I s (pairs x b (n+1)) = v := by
      rw [pairs, afterSteps, List.foldl_append]
      rfl
    rw [eq]
    have same (i : Nat) (h : i + 24 ≤ d) : v.elts i = t.elts i :=
      (saved i (by omega)).trans (past i h)
    refine ⟨fun z hz => (same z (by unfold d; omega)).trans (keep _ hz), ?_⟩
    intro i hi hi'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · rw [same _ (by unfold d; omega), same _ (by unfold d; omega)]
      exact val _ lt hi'
    · exact ⟨(saved _ (by omega)).trans now, tail⟩

private def five (w b : Nat) : List Step :=
  [.op .mul (w + 48) (w + 24) (b + 24), .op .add (w + 48) (w + 48) b,
   .op .mul w w (w + 48), .copy (w + 72) (w + 24), .op .mul (w + 24) (w + 24) (w + 72)]

private def body (w b : Nat) : Nat → List Step
  | 0 => []
  | n+1 => five w b ++ body w (b + 48) n

private def startOps (w b n : Nat) : List Step :=
  .copy w cellsN :: .copy (w + 24) (cellsN + 48) :: body w b n

private theorem factor_eq (x z : Ext) :
    add (CommRingOps.mul z (CommRingOps.sub x (CommRingOps.sub one x))) (CommRingOps.sub one x) =
      eqBit x z := by
  unfold eqBit
  field_alg

private theorem next_factor (E : Env) (I : Bytes) (s : VSt) (w b : Nat) (x z : Ext)
    (low : b + 48 ≤ w) (u : s.elts b = some (CommRingOps.sub one x))
    (v : s.elts (b + 24) = some (CommRingOps.sub x (CommRingOps.sub one x)))
    (pow : s.elts (w + 24) = some z) :
    let t := afterSteps E I s (five w b)
    inputs E I w (five w b) s = [(.factor, eqBit x z)] ∧
    t.elts (w + 24) = some (CommRingOps.mul z z) ∧
    ∀ a, a + 24 ≤ w → t.elts a = s.elts a := by
  let s₁ := Step.val1 E I (.op .mul (w + 48) (w + 24) (b + 24)) s
  let s₂ := Step.val1 E I (.op .add (w + 48) (w + 48) b) s₁
  let s₃ := Step.val1 E I (.op .mul w w (w + 48)) s₂
  let s₄ := Step.val1 E I (.copy (w + 72) (w + 24)) s₃
  let t := Step.val1 E I (.op .mul (w + 24) (w + 24) (w + 72)) s₄
  have one₁ : s₁.elts (w + 48) = some (CommRingOps.mul z (CommRingOps.sub x (CommRingOps.sub one x))) := by
    simp only [s₁, Step.val1, VSt.put_self, FOp.val, VSt.val_of _ v, VSt.val_of _ pow]
  have atb : s₁.elts b = some (CommRingOps.sub one x) := by
    unfold s₁
    simp only [Step.val1, VSt.put_far _ _ (show b + 24 ≤ w + 48 ∨ w + 48 + 24 ≤ b by omega), VSt.need_elts, u]
  have out : s₂.val (w + 48) = eqBit x z := by
    apply VSt.val_of
    simp only [s₂, Step.val1, VSt.put_self, FOp.val, VSt.val_of _ one₁, VSt.val_of _ atb, factor_eq]
  have saved : s₃.elts (w + 24) = some z := by
    simp only [s₃, s₂, s₁, Step.val1]
    rw [VSt.put_far _ _ (.inr (by omega)), VSt.need_elts,
        VSt.put_far _ _ (.inl (by omega)), VSt.need_elts, VSt.put_far _ _ (.inl (by omega))]
    exact pow
  have left : s₄.elts (w + 24) = some z := by
    simp only [s₄, Step.val1]
    rw [VSt.put_far _ _ (.inl (by omega))]
    exact saved
  have right : s₄.elts (w + 72) = some z := by
    simp only [s₄, Step.val1, VSt.put_self, VSt.val_of _ saved]
  have square : t.elts (w + 24) = some (CommRingOps.mul z z) := by
    simp only [t, Step.val1, VSt.put_self, FOp.val, VSt.val_of _ left, VSt.val_of _ right]
  refine ⟨?_, square, ?_⟩
  · rw [five, inputs_away, inputs_away, inputs_factor, inputs_away, inputs_away]
    · change [(Kind.factor, s₂.val (w + 48))] = _
      rw [out]
    all_goals simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]; omega
  · intro a ha
    change t.elts a = _
    simp only [t, s₄, s₃, s₂, s₁, Step.val1]
    repeat rw [VSt.put_far _ _ (.inl (by omega)), VSt.need_elts]

private theorem factors (E : Env) (I : Bytes) (s : VSt) (w b : Nat) (xs : List Ext) (z : Ext)
    (low : b + 48 * xs.length ≤ w) (h : paired s b xs) (pow : s.elts (w + 24) = some z) :
    inputs E I w (body w b xs.length) s =
      List.zipWith (fun x y => (Kind.factor, eqBit x y)) xs (Opening.powPt z xs.length) := by
  induction xs generalizing b s z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at low ⊢
    have head := h 0 (by simp)
    obtain ⟨emitted, square, keep⟩ := next_factor E I s w b x z (by omega) head.1 head.2 pow
    rw [body, inputs_append, emitted, Opening.powPt, List.zipWith_cons_cons, List.singleton_append]
    apply congrArg (List.cons _)
    refine ih _ _ _ (by omega) ?_ square
    intro i hi
    have old := h (i+1) (by simpa using hi)
    rw [keep _ (by omega), keep _ (by omega), show b + 48 + 48*i = b + 48*(i+1) by omega]
    exact old

/-- The 13 powers of gamma lie between the pairs and the weight. -/
private def powers (p : Plan) (g : Nat) : List Step :=
  .copy g cellsN :: (List.range 12).map fun j =>
    .op .mul (g + 24*(j+1)) (g + 24*j) (Sections.pubAt p)

private def middle (g : Nat) : Step → Bool
  | .copy d .. | .op _ d .. => decide (g ≤ d)
  | _ => false

private theorem past (E : Env) (I : Bytes) (g z : Nat) (h : z + 24 ≤ g)
    (xs : List Step) (good : xs.all (middle g) = true) (s : VSt) :
    (afterSteps E I s xs).elts z = s.elts z := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at good
    change (afterSteps E I (Step.val1 E I st s) xs).elts z = _
    rw [ih good.2]
    have hst := good.1
    cases st <;> simp only [middle, Bool.false_eq_true, decide_eq_true_eq] at hst
    all_goals exact VSt.put_far _ _ (.inl (Nat.le_trans h hst))

private theorem skipped (E : Env) (I : Bytes) (w : Nat) (xs : List Step)
    (good : xs.all (ClosingFrame.flat 0 w) = true) (s : VSt) : inputs E I w xs s = [] := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at good
    rw [inputs_away _ _ _ _ _ _ good.1]
    exact ih good.2 _

private def bAt (p : Plan) := Sections.EndCheck.sent p + 24
private def gAt (p : Plan) := bAt p + 48*p.n
private def setup (p : Plan) := pairs (layoutOf p).x (bAt p) p.n ++ powers p (gAt p)
private def first (p : Plan) := setup p ++ startOps (Sections.EndCheck.weight p) (bAt p) p.n

private noncomputable def code (p : Plan) (name : List UInt64) :=
  let l := ClosingFrame.fast p name
  primitiveSteps ((l.take (l.length - 3)).drop (ClosingFrame.throughOpening p name).length)

set_option maxRecDepth 35000 in
set_option maxHeartbeats 800000 in
private theorem program_prefix {p : Plan} (hp : MultiPlan p) (name : List UInt64) :
    (code p name).take (first p).length = first p := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  generalize p.cols = cols
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨a,b⟩ <;> kernel_rfl

private theorem bounds {p : Plan} (hp : MultiPlan p) :
    cellsN + 72 ≤ bAt p ∧ (layoutOf p).x + 24 * p.n ≤ bAt p ∧
    bAt p + 48*p.n ≤ Sections.EndCheck.weight p ∧
    (powers p (gAt p)).all (middle (gAt p)) = true ∧
    (setup p).all (ClosingFrame.flat 0 (Sections.EndCheck.weight p)) = true := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  change cellsN + 72 ≤ bAt q ∧ (layoutOf q).x + 24 * q.n ≤ bAt q ∧
    bAt q + 48*q.n ≤ Sections.EndCheck.weight q ∧
    (powers q (gAt q)).all (middle (gAt q)) = true ∧
    (setup q).all (ClosingFrame.flat 0 (Sections.EndCheck.weight q)) = true
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem prepared {p : Plan} (hp : MultiPlan p) (E : Env) (I : Bytes)
    (s : VSt) (xs : List Ext) (len : xs.length = p.n)
    (unit : s.elts cellsN = some one)
    (coords : ∀ i, ∀ hi : i < xs.length, s.elts ((layoutOf p).x + 24*i) = some xs[i]) :
    let t := afterSteps E I s (setup p)
    paired t (bAt p) xs ∧ t.elts cellsN = s.elts cellsN ∧
      t.elts (cellsN + 48) = s.elts (cellsN + 48) := by
  obtain ⟨lo, fit, _, mid, _⟩ := bounds hp
  obtain ⟨low, vals⟩ := form_pairs E I s _ (bAt p) xs (by omega) (by rw [len]; exact fit)
    unit coords p.n (by omega)
  let u := afterSteps E I s (pairs (layoutOf p).x (bAt p) p.n)
  have keep (i : Nat) (hi : i + 24 ≤ bAt p + 48*p.n) :
      (afterSteps E I s (setup p)).elts i = u.elts i := by
    unfold setup afterSteps
    rw [List.foldl_append]
    exact past E I _ i hi _ mid u
  refine ⟨?_, (keep _ (by omega)).trans (low _ (by omega)), (keep _ (by omega)).trans (low _ lo)⟩
  intro i hi
  rw [keep _ (by omega), keep _ (by omega)]
  exact vals i (by omega) hi

private theorem initial_inputs (E : Env) (I : Bytes) (s : VSt) (w b : Nat)
    (xs : List Ext) (z : Ext) (low : cellsN + 72 ≤ b) (hi : b + 48*xs.length ≤ w)
    (unit : s.elts cellsN = some one) (zeta : s.elts (cellsN + 48) = some z)
    (h : paired s b xs) :
    inputs E I w (startOps w b xs.length) s =
      (Kind.seed, one) :: List.zipWith (fun x y => (Kind.factor, eqBit x y)) xs (Opening.powPt z xs.length) := by
  let t := Step.val1 E I (.copy w cellsN) s
  let u := Step.val1 E I (.copy (w + 24) (cellsN + 48)) t
  have stable (i : Nat) (h : i + 24 ≤ w) : u.elts i = s.elts i := by
    simp only [u, t, Step.val1]
    rw [VSt.put_far _ _ (.inl (by omega)), VSt.need_elts, VSt.put_far _ _ (.inl h)]
    rfl
  have z' : t.elts (cellsN + 48) = some z := by
    simp only [t, Step.val1]
    rw [VSt.put_far _ _ (.inl (by omega))]
    exact zeta
  have pow : u.elts (w + 24) = some z := by
    simp only [u, Step.val1, VSt.put_self, VSt.val_of _ z']
  rw [startOps, inputs_seed, inputs_away, VSt.val_of _ unit]
  · apply congrArg (List.cons _)
    refine factors E I u w b xs z hi ?_ pow
    intro i hi'
    rw [stable _ (by omega), stable _ (by omega)]
    exact h i hi'
  · simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega

attribute [local irreducible] runV mainSteps weightAddr

private theorem program_eq (p : Plan) (cap : ByteArray) :
    program p cap = code p (circuitName p cap) := by
  unfold program ClosingFrame.between Sections.beforeLast code ClosingFrame.fast mainSteps
  rw [CutTrace.build_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- No arithmetic agreement is needed up through the first `n+1` inputs
to the accumulator. These are one and all the factors at the powers of ζ. -/
theorem seed {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes) :
    (actual p cap I).take (p.n+1) = (expected p (circuitName p cap) I).take (p.n+1) := by
  let name := circuitName p cap
  let x := (points p name I).alpha
  let z := zetaC p name I
  let E := envOf p cap false
  let s := startState p cap I
  let w := Sections.EndCheck.weight p
  let b := bAt p
  let terms := (Kind.seed, one) :: List.zipWith (fun a y => (Kind.factor, eqBit a y)) x (Opening.powPt z p.n)
  obtain ⟨len, _, nz⟩ := point_sizes hp name I
  change x.length = p.n at len
  have coords (i : Nat) (hi : i < x.length) : s.elts ((layoutOf p).x + 24*i) = some x[i] :=
    coordinates_at hp cap I (fun _ _ => []) zero i (by omega) hi
  obtain ⟨u, ζ⟩ := initial_at hp cap I
  obtain ⟨lo, _, high, _, flat⟩ := bounds hp
  obtain ⟨form, one', ζ'⟩ := prepared hp E I s x len u coords
  have init := initial_inputs E I _ w b x z lo (by rw [len]; exact high) (one'.trans u) (ζ'.trans ζ) form
  rw [len] at init
  have prefix_eq : inputs E I w (first p) s = terms := by
    rw [first, inputs_append, skipped _ _ _ _ flat, List.nil_append]
    exact init
  have addr : weightAddr p cap = w := by
    have lay := Front.dimensions p hp
    rw [Sections.weightAddr_eq p cap lay, Sections.sentAddr_eq p cap lay]
    rfl
  have eq : program p cap = code p name := program_eq p cap
  have split := List.take_append_drop (first p).length (code p name)
  rw [program_prefix hp name] at split
  have count : terms.length = p.n+1 := by
    change (Opening.powPt z p.n).length = p.n at nz
    simp only [terms, List.length_cons, List.length_zipWith, len, nz, Nat.min_self]
  have left : (actual p cap I).take (p.n+1) = terms := by
    unfold actual
    rw [addr, eq, ← split, inputs_append, prefix_eq, ← count, List.take_left]
  rw [left]
  let c := Front.coins p name I
  let v := Dsig.LastProof.truthsH p.k p.nch (eqTab x) p.cols c
  change terms = (terms ++ groups c.gamma [1,7,3,4*p.nch,1,1] (v.drop 1) c.gamma ++
    (points p name I).batches.map (fun bt => (Kind.batch, Opening.batchTerm bt.1
      (bt.2.2.1.map fun y => Opening.eqPow y (x.drop bt.2.2.2)) (Opening.eqPow bt.2.1 (x.drop bt.2.2.2))))).take _
  rw [List.append_assoc, ← count, List.take_left]

/-- A discrepant update must add one of seven products or an opening
batch. The position is the first discrepancy, so the entire prefix of
the recorded terms agrees. -/
theorem first_addend {p : Plan} (hp : MultiPlan p) {cap : ByteArray} {I : Bytes}
    (diff : Different p cap I) :
    let xs := actual p cap I
    let ys := expected p (circuitName p cap) I
    ∃ i, p.n + 1 ≤ i ∧ i < (schedule p).length ∧ ∃ k a b,
      (k = Kind.product ∨ k = Kind.batch) ∧ xs[i]? = some (k, a) ∧ ys[i]? = some (k, b) ∧
      a ≠ b ∧ xs.take i = ys.take i := by
  obtain ⟨i, hi, a, b, left, right, ne, pre⟩ := diff
  have low : p.n + 1 ≤ i := by
    apply Nat.le_of_not_lt
    intro short
    have h := congrArg (fun ts : List Term => ts[i]?) (seed hp cap I)
    simp only [List.getElem?_take, ite_eq_left short, left, right, Option.some.injEq, Prod.mk.injEq] at h
    exact ne h.2
  refine ⟨i, low, hi, (schedule p)[i], a, b, ?_, left, right, ne, pre⟩
  have h : (schedule p)[i] ∈ (schedule p).drop (p.n + 1) := by
    refine List.mem_drop_iff_getElem.mpr ⟨i - (p.n + 1), by omega, ?_⟩
    simp only [Nat.add_sub_of_le low]
  have tail : (schedule p).drop (p.n + 1) =
      List.replicate 7 Kind.product ++ List.replicate (p.rounds.length - 1) Kind.batch := by
    rw [schedule, List.append_assoc (_ ++ _), List.drop_left']
    simp [Nat.add_comm]
  rw [tail, List.mem_append] at h
  exact h.imp (fun m => (List.mem_replicate.mp m).2) (fun m => (List.mem_replicate.mp m).2)

/-- The custody-size schedule is nonempty for any choice of column rows.
It uses thirty initial inputs, seven products and four batches. -/
theorem custody_count (a b : Nat) (cap : ByteArray) (I : Bytes) :
    let p := { plan18 with cols := some (a,b) }
    (actual p cap I).length = 41 ∧ (expected p (circuitName p cap) I).length = 41 ∧
    (actual p cap I).take 30 = (expected p (circuitName p cap) I).take 30 := by
  intro p
  have hp : MultiPlan p := ⟨plan18, by simp, rfl⟩
  have eq (l : List Term) (h : l.map Prod.fst = schedule p) : l.length = 41 :=
    (List.length_map (as := l) Prod.fst).symm.trans ((congrArg List.length h).trans rfl)
  exact ⟨eq _ (actual_schedule hp cap I), eq _ (expected_schedule hp _ I), seed hp cap I⟩

#assert_std_axioms seed first_addend custody_count

end SolanaLift.LastProof.OpeningRun.Weight
