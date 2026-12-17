import PanZk.Zkvm.CycleSound

/-! # Segments of a frontier history under a tree registration

`panzk_zkvm::word_ivc::sem::EndpointIvc` registers the SemVM endpoint lane
as the Step of a tree (`Cycle::register_tree`) whose leaves are the empty
segment. A state is nine words `[f, s₀..s₃, t₀..t₃]`: `f` is zero for the
empty segment and all ones otherwise, `s` and `t` are the frontier
commitments the segment starts and ends at.

* `segStep` is the Lean-emitted fragment the Rust lane composition embeds:
  it reads the state (words 0–8) and a free start `a` (9–12), feeds the
  lane its start commitment (13–16), receives the commitment the lane ends
  at (17–20) and writes the next state (21–29). An empty segment starts at
  `a`, any other at its own end.
* `segJoin` composes two segments: either one may be empty, and two
  nonempty ones must meet (`t` of the left is `s` of the right).

`run_segments`: for any relation `E` the lane enforces between the
commitment it starts from and the one it ends at, every state a tree of
these Steps and Joins reaches from the empty leaf is empty or a nonempty
`E`-path from `s` to `t`. `E` is the lane as Rust composes it; the words
13–16 and 17–20 are identified with the lane's input and output
commitments in that composition (the lowering assumption of `CycleLanes`).
-/
namespace PanZk.Zkvm.CycleSegment
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter
open WordLin (word)
set_option autoImplicit false

/-- The mask of a nonempty segment. -/
def ones : Word := BitVec.allOnes 64

@[simp] theorem ones_and (x : Word) : ones &&& x = x := BitVec.allOnes_and

/-- `dst = base ⊕ (a ∧ b)` in one row. -/
private def upd (dst : Nat) (base a b : WordLin) : WordAndRow :=
  ⟨a, b, base.xor (word dst)⟩

private theorem upd_iff (dst : Nat) (base a b : WordLin) (w : Nat → Word) :
    (upd dst base a b).Sat w ↔ w dst = base.eval w ^^^ (a.eval w &&& b.eval w) := by
  rw [WordAndRow.sat_iff]
  simp only [upd, WordLin.eval_xor, WordLin.eval_word]
  constructor
  · intro h
    rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro h
    rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `dst` is `x` where mask `m` is set and `base` elsewhere. -/
private def pick (dst m x base : Nat) : WordAndRow :=
  upd dst (word base) (word m) ((word x).xor (word base))

private theorem pick_iff (dst m x base : Nat) (w : Nat → Word) :
    (pick dst m x base).Sat w ↔ w dst = w base ^^^ (w m &&& (w x ^^^ w base)) := by
  simp [pick, upd_iff, WordLin.eval_xor]

/-- `g ∧ (x ⊕ y) = 0`: where `g` is set, `x` and `y` agree. -/
private def meet (g x y : Nat) : WordAndRow := ⟨word g, (word x).xor (word y), WordLin.zero⟩

private theorem meet_iff (g x y : Nat) (w : Nat → Word) :
    (meet g x y).Sat w ↔ (w g &&& (w x ^^^ w y)) = 0#64 := by
  simp [meet, WordAndRow.sat_iff, WordLin.eval_xor]

private theorem pick_zero (b y : Word) : b ^^^ (0#64 &&& y) = b := by simp

private theorem xor_cancel (b x : Word) : b ^^^ (x ^^^ b) = x := by
  rw [BitVec.xor_comm x b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem pick_ones (b x : Word) : b ^^^ (ones &&& (x ^^^ b)) = x := by
  rw [ones_and, BitVec.xor_comm x b, ← BitVec.xor_assoc, BitVec.xor_self,
    BitVec.zero_xor]

/-- The Step fragment. Words: `f` 0, `s` 1–4, `t` 5–8, free start `a`
    9–12, the lane's start 13–16 and end 17–20, next state 21–29. -/
def segStep : WordCircuit :=
  { numWords := 30, inputWords := 9, outputOffset := 21, outputWords := 9,
    andRows := [
      WordAndRow.eqLin (word 21) (WordLin.const ones),
      pick 13 0 5 9, pick 14 0 6 10, pick 15 0 7 11, pick 16 0 8 12,
      pick 22 0 1 9, pick 23 0 2 10, pick 24 0 3 11, pick 25 0 4 12,
      WordAndRow.eqLin (word 26) (word 17), WordAndRow.eqLin (word 27) (word 18),
      WordAndRow.eqLin (word 28) (word 19), WordAndRow.eqLin (word 29) (word 20)],
    mulRows := [] }

/-- The Join program. Words: left `f s t` 0–8, right `f s t` 9–17, the
    joined state 18–26, both-nonempty mask 27. -/
def segJoin : WordCircuit :=
  { numWords := 28, inputWords := 18, outputOffset := 18, outputWords := 9,
    andRows := [
      upd 18 ((word 0).xor (word 9)) (word 0) (word 9),
      upd 27 WordLin.zero (word 0) (word 9),
      pick 19 0 1 10, pick 20 0 2 11, pick 21 0 3 12, pick 22 0 4 13,
      pick 23 9 14 5, pick 24 9 15 6, pick 25 9 16 7, pick 26 9 17 8,
      meet 27 5 10, meet 27 6 11, meet 27 7 12, meet 27 8 13],
    mulRows := [] }

/-- The ports `Program::join_from_lean_wprg` derives from the header of
    `segJoin`: two states in, one out, nothing published. -/
def joinPorts : Ports :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
    [18, 19, 20, 21, 22, 23, 24, 25, 26], [], []⟩

/-- The registered Step relation: `segStep` around a lane that relates
    the commitment at words 13–16 to the one at 17–20 by `E`. Nothing is
    published. -/
def StepRel (E : List Word → List Word → Prop) (st x st' : List Word) : Prop :=
  ∃ w : Nat → Word, segStep.Sat w ∧ x = [] ∧
    st = [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8] ∧
    st' = [w 21, w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29] ∧
    E [w 13, w 14, w 15, w 16] [w 17, w 18, w 19, w 20]

/-- A nonempty sequence of `E` steps from `s` to `t`. -/
inductive Path (E : List Word → List Word → Prop) : List Word → List Word → Prop where
  | one {s t} : E s t → Path E s t
  | snoc {s m t} : Path E s m → E m t → Path E s t

theorem Path.trans {E : List Word → List Word → Prop} {s m t : List Word}
    (p : Path E s m) (q : Path E m t) : Path E s t := by
  induction q with
  | one e => exact .snoc p e
  | snoc _ e ih => exact .snoc ih e

/-- The empty segment, the state of every leaf. -/
def empty : List Word := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- Empty, or a nonempty `E`-path between the two commitments. -/
def Segment (E : List Word → List Word → Prop) (st : List Word) : Prop :=
  st = empty ∨ ∃ s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Word,
    st = [ones, s₀, s₁, s₂, s₃, t₀, t₁, t₂, t₃] ∧ Path E [s₀, s₁, s₂, s₃] [t₀, t₁, t₂, t₃]

/-- **A Step extends a segment by one lane step.** From the empty
    segment it starts at the free word `a`; from any other it starts at
    the segment's end. Either way the result is nonempty. -/
theorem step_segment {E : List Word → List Word → Prop} {m x t : List Word}
    (seg : Segment E m) (rel : StepRel E m x t) : Segment E t := by
  obtain ⟨w, sat, -, rfl, rfl, e⟩ := rel
  have rows := sat.1
  simp only [segStep, List.forall_mem_cons, pick_iff,
    WordAndRow.sat_eqLin_iff, WordLin.eval_word, WordLin.eval_const] at rows
  obtain ⟨f, a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3⟩ := rows
  right
  rcases seg with h | ⟨s₀, s₁, s₂, s₃, t₀, t₁, t₂, t₃, h, path⟩
  · simp only [empty, List.cons.injEq, and_true] at h
    obtain ⟨h0, -, -, -, -, -, -, -, -⟩ := h
    rw [h0, pick_zero] at a0 a1 a2 a3 b0 b1 b2 b3
    refine ⟨w 9, w 10, w 11, w 12, w 17, w 18, w 19, w 20, ?_, .one ?_⟩
    · simp [f, b0, b1, b2, b3, c0, c1, c2, c3]
    · rwa [a0, a1, a2, a3] at e
  · simp only [List.cons.injEq, and_true] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    rw [h0, pick_ones] at a0 a1 a2 a3 b0 b1 b2 b3
    refine ⟨s₀, s₁, s₂, s₃, w 17, w 18, w 19, w 20, ?_, .snoc path ?_⟩
    · simp [f, b0, b1, b2, b3, c0, c1, c2, c3, h1, h2, h3, h4]
    · rwa [a0, a1, a2, a3, h5, h6, h7, h8] at e

#assert_std_axioms step_segment

private theorem link {g x y : Word} (hg : g = ones) (h : (g &&& (x ^^^ y)) = 0#64) : x = y := by
  rw [hg, ones_and] at h
  exact (bitvec_xor_eq_zero_iff x y).1 h

/-- **A Join composes two segments.** An empty side leaves the other;
    two nonempty segments are accepted only where the left one ends at
    the right one's start, and then the result runs from the left start
    to the right end. -/
theorem join_segment {E : List Word → List Word → Prop} {l r x t : List Word}
    (sl : Segment E l) (sr : Segment E r) (rel : JoinRelation segJoin joinPorts l r x t) :
    Segment E t := by
  obtain ⟨w, sat, -, hin, -, rfl⟩ := rel
  have rows := sat.1
  simp only [segJoin, List.forall_mem_cons, pick_iff, meet_iff,
    upd_iff, WordLin.eval_word, WordLin.eval_xor, WordLin.eval_zero, BitVec.zero_xor] at rows
  obtain ⟨f, g, s0, s1, s2, s3, t0, t1, t2, t3, k0, k1, k2, k3, -⟩ := rows
  simp only [joinPorts, List.map] at hin ⊢
  rcases sl with hl | ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, hl, pl⟩ <;>
    rcases sr with hr | ⟨c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, hr, pr⟩ <;>
    subst hl hr <;>
    simp only [empty, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hin <;>
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ :=
      hin
  · left
    simp [empty, f, s0, s1, s2, s3, t0, t1, t2, t3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, e11, e12, e13, e14, e15, e16, e17]
  · right
    refine ⟨c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, ?_, pr⟩
    simp [f, s0, s1, s2, s3, t0, t1, t2, t3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, e11, e12, e13, e14, e15, e16, e17]
  · right
    refine ⟨a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃, ?_, pl⟩
    simp [f, s0, s1, s2, s3, t0, t1, t2, t3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, e11, e12, e13, e14, e15, e16, e17]
  · right
    have hg : w 27 = ones := by rw [g, e0, e9]; simp
    have m0 : b₀ = c₀ := by have h := link hg k0; rwa [e5, e10] at h
    have m1 : b₁ = c₁ := by have h := link hg k1; rwa [e6, e11] at h
    have m2 : b₂ = c₂ := by have h := link hg k2; rwa [e7, e12] at h
    have m3 : b₃ = c₃ := by have h := link hg k3; rwa [e8, e13] at h
    refine ⟨a₀, a₁, a₂, a₃, d₀, d₁, d₂, d₃, ?_, pl.trans ?_⟩
    · simp [f, s0, s1, s2, s3, t0, t1, t2, t3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
        e10, e11, e12, e13, e14, e15, e16, e17, xor_cancel]
    · rwa [m0, m1, m2, m3]

#assert_std_axioms join_segment

/-- **Every reachable state is a segment.** Any tree of registered Steps
    and Joins from the empty leaf ends in the empty segment or in a
    nonempty `E`-path from its start commitment to its end commitment. -/
theorem run_segments {E : List Word → List Word → Prop} {log : Log} {t : List Word}
    (run : Run (StepRel E) (JoinRelation segJoin joinPorts) (· = empty) log t) : Segment E t := by
  induction run with
  | leaf st => exact .inl st
  | step _ rel ih => exact step_segment ih rel
  | join _ _ rel ihl ihr => exact join_segment ihl ihr rel

#assert_std_axioms run_segments

/-- Instance checks: the emitted bytes of the two circuits decode back to
    them. -/
theorem segStep_decode : decodeWordCircuitWprg (encodeWordCircuitWprg segStep) = .ok segStep := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

theorem segJoin_decode : decodeWordCircuitWprg (encodeWordCircuitWprg segJoin) = .ok segJoin := by
  apply decodeWordCircuitWprg_encode
  unfold WordCircuit.FitsU32
  decide +kernel

#assert_std_axioms segStep_decode segJoin_decode

end PanZk.Zkvm.CycleSegment
