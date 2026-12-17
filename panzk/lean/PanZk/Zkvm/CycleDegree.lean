import PanZk.Zkvm.CycleSound

/-! # The line degree of a registration: selection and the envelope

`docs/notes/cycle-degree.md` argues that the registered polynomial of a
tree restricted to a line has degree at most 81 (the `hw`/`hc` premises
of `CycleSound.adaptive`). The argument has three parts; two are proved
here and one remains an assumption about the Rust evaluator.

1. **Selection** (`blend_bounded`, `maps_bounded`): the four keys' maps are
   blended by two selector coordinates (`CycleSound.blend`, one `lerp` per
   selector), which adds exactly two to the degree of the keys' own maps.
   So `Bounded 81 k.maps.weight` and `Bounded 80 k.maps.correction` follow
   from `Bounded 79` and `Bounded 78` for each key.
2. **The envelope** (`row_le`, `key_le`): the note's per-contribution table
   (`rowBounds`) has every entry at most 79 for every registration inside
   the envelope `Maps::check` enforces: at most 28 table variables, at
   most 128 regions, link dimensions `r + l + p ≤ 43`, outer widths at
   most 31, segment widths at most the table's, lift widths at most 16,
   and scale indices up to `N + 8`. The popcount bound `h(j) ≤ 7` for
   every index `j ≤ 136` is checked by `decide`.
3. **Per contribution** (assumed, `KeyDegree`): that `Query::evaluate_at`
   of one key along any line is a sum of terms each of degree at most its
   row of `rowBounds`. No Lean model of the lifted evaluator exists; the
   note's sections "Why these degrees hold off the fresh locus" are the
   argument, and `CycleSound.adaptive` keeps the premise in this form.

`tree_degree` composes 1 and 2: a registration inside the envelope whose
keys satisfy `KeyDegree` meets `adaptive`'s degree premises.
-/

namespace PanZk.Zkvm.CycleDegree

open PanZk.Zkvm.CycleSound PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter

set_option autoImplicit false

variable {ι : Type}

/-! ## Selection -/

theorem lerp_bounded {d : Nat} (s : ι) {f g : (ι → E) → E} (hf : Bounded d f) (hg : Bounded d g) :
    Bounded (d + 1) (fun x => lerp (f x) (g x) (x s)) := by
  have hsum : Bounded d (fun x => f x + g x) := by simpa using hf.plus hg
  have hprod : Bounded (1 + d) (fun x => x s * (f x + g x)) := (coord s).times hsum
  have h := hf.plus hprod
  have e : max d (1 + d) = d + 1 := by omega
  rw [e] at h
  simpa [lerp] using h

/-- Two selectors add two degrees to the four maps, off the Boolean cube
    as on it. -/
theorem blend_bounded {d : Nat} (lo hi : ι) {f g h i : (ι → E) → E}
    (hf : Bounded d f) (hg : Bounded d g) (hh : Bounded d h) (hi' : Bounded d i) :
    Bounded (d + 2) (blend lo hi f g h i) := by
  have a := lerp_bounded lo hf hg
  have b := lerp_bounded lo hh hi'
  have c := lerp_bounded hi a b
  have e : blend lo hi f g h i = fun x => lerp (lerp (f x) (g x) (x lo)) (lerp (h x) (i x) (x lo)) (x hi) := rfl
  rw [e]; exact c

/-- The registration's maps from the keys' own: `adaptive`'s premises
    `Bounded 81 k.maps.weight`, `Bounded 80 k.maps.correction` from
    `Bounded 79` and `Bounded 78` for each of the four keys. -/
theorem maps_bounded (k : Keys ι)
    (hw : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], Bounded 79 m.weight)
    (hc : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], Bounded 78 m.correction) :
    Bounded 81 k.maps.weight ∧ Bounded 80 k.maps.correction :=
  ⟨blend_bounded k.lo k.hi (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)),
   blend_bounded k.lo k.hi (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp))⟩

/-! ## The envelope -/

/-- Set bits of `j`. -/
def popcount (j : Nat) : Nat := (List.range 8).countP fun b => j.testBit b

/-- Every scale index of a registration is at most `128 + 8`; such an
    index has at most seven set bits. -/
theorem popcount_le : ∀ j, j ≤ 136 → popcount j ≤ 7 := by
  intro j hj
  have : ∀ j < 137, popcount j ≤ 7 := by decide
  exact this j (by omega)

/-- What `Maps::check` admits (`cycle.rs`; `docs/notes/cycle-degree.md`,
    "Registration conditions"). `outer`, `segment` and `lift` are the
    largest of each over the key. -/
structure Envelope where
  n : Nat
  N : Nat
  R : Nat
  outer : Nat
  segment : Nat
  liftTr : Nat
  liftSq : Nat
  n_le : n ≤ 28
  N_le : N ≤ 128
  R_le : R ≤ 43
  outer_le : outer ≤ 31
  segment_le : segment ≤ n
  liftTr_le : liftTr ≤ 16
  liftSq_le : liftSq ≤ 16

/-- The note's per-contribution table for a scale index `j`: word or
    extension algebra, extension tail, static links and pin weight, FFT
    codeword and coefficients (with a block coordinate), transcript,
    squeeze. -/
def rowBounds (e : Envelope) (j : Nat) : List Nat :=
  [popcount j + e.n + 2 + e.outer, popcount j + e.n - 3 + e.segment, popcount j + e.n + 1 + e.R,
   popcount j + e.n + 1, popcount j + e.n + e.liftTr, popcount j + e.n + e.liftSq]

/-- **Every row of the table is at most 79** for every registration inside
    the envelope and every scale index it uses. -/
theorem row_le (e : Envelope) (j : Nat) (hj : j ≤ e.N + 8) : ∀ b ∈ rowBounds e j, b ≤ 79 := by
  have hp := popcount_le j (by have := e.N_le; omega)
  have := e.n_le; have := e.R_le; have := e.outer_le; have := e.segment_le
  have := e.liftTr_le; have := e.liftSq_le
  intro b hb
  simp only [rowBounds, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The largest row over every scale index the registration uses. -/
def tableMax (e : Envelope) : Nat := ((List.range (e.N + 9)).flatMap (rowBounds e)).foldl max 0

theorem foldl_max_le (xs : List Nat) (a c : Nat) (ha : a ≤ c) (h : ∀ b ∈ xs, b ≤ c) : xs.foldl max a ≤ c := by
  induction xs generalizing a with
  | nil => simpa
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.2 ⟨ha, h y (by simp)⟩) fun b hb => h b (by simp [hb])

/-- **The table's maximum is at most 79** inside the envelope. -/
theorem tableMax_le (e : Envelope) : tableMax e ≤ 79 :=
  foldl_max_le _ 0 79 (by decide) fun b hb => by
    obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
    exact row_le e j (by have := List.mem_range.1 hj; omega) b hb

/-- The assumed part: one key's weight along any line has degree at most
    the table's maximum, and its correction (no batching factor) one less.
    Discharged by the per-contribution argument of
    `docs/notes/cycle-degree.md` about `Query::evaluate_at`; no Lean model
    of the lifted evaluator exists. -/
def KeyDegree (e : Envelope) (m : Maps ι) : Prop :=
  Bounded (tableMax e) m.weight ∧ Bounded (tableMax e - 1) m.correction

theorem weaken {d n : Nat} {f : (ι → E) → E} (h : Bounded d f) (le : d ≤ n) : Bounded n f := by
  intro x y
  obtain ⟨p, hp, hv⟩ := h x y
  exact ⟨p, Nat.le_trans hp (Nat.succ_le_succ le), hv⟩

theorem key_le (e : Envelope) (m : Maps ι) (h : KeyDegree e m) :
    Bounded 79 m.weight ∧ Bounded 78 m.correction :=
  ⟨weaken h.1 (tableMax_le e), weaken h.2 (by have := tableMax_le e; omega)⟩

/-- **The line degree of a registration.** Every registration inside the
    envelope whose four keys satisfy `KeyDegree` meets the degree premises
    of `CycleSound.adaptive`: its blended maps have degree at most 81
    (weight) and 80 (correction) along every line. -/
theorem tree_degree (e : Envelope) (k : Keys ι)
    (h : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], KeyDegree e m) :
    Bounded 81 k.maps.weight ∧ Bounded 80 k.maps.correction :=
  maps_bounded k (fun m hm => (key_le e m (h m hm)).1) (fun m hm => (key_le e m (h m hm)).2)

set_option exponentiation.threshold 321 in
/-- `CycleSound.full_field` with its degree premises discharged by the
    envelope and `KeyDegree` of the four keys. -/
theorem full_field_of_envelope (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (κ : Kind) (count : PanZk.Zkvm.CycleCounter.Counter) (rounds : Nat)
    (e : Envelope) (h : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], KeyDegree e m) :
    failures A R J L H G k p κ count rounds Dsig.BinField.BinExt320.elems * 2^320 ≤
      81 * rounds * (2^320)^rounds :=
  full_field A R J L H G k p κ count rounds (tree_degree e k h).1 (tree_degree e k h).2

end PanZk.Zkvm.CycleDegree
