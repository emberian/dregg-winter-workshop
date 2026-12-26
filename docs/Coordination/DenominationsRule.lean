import Coordination.DenominationsField
import Coordination.DenominationsTransport

/-! # Allocation rules with arbitrary probabilities

For fixed parts and a fixed number of recipients the assignments form a
finite set, so a probability law on them is a non-negative weight function
with sum one. The weights here lie in any ordered field. A coupling of two
laws of a part count is likewise a weight function on pairs of counts. -/
namespace Coordination.Denominations.Minimax
open OrderedField

/-- All lists of `m` entries below `r`. -/
def words (r : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range r).flatMap fun j => (words r m).map (j :: ·)

theorem mem_words {r m : Nat} {i : List Nat} :
    i ∈ words r m ↔ i.length = m ∧ ∀ j ∈ i, j < r := by
  induction m generalizing i with
  | zero => cases i <;> simp [words]
  | succ m ih =>
    cases i with
    | nil => simp [words]
    | cons j i =>
      simp only [words, List.mem_flatMap, List.mem_range, List.mem_map, ih, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨_,h,_,⟨a,b⟩,e⟩
        simp only [List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨a,h,b⟩
      · rintro ⟨a,h,b⟩
        exact ⟨j,h,i,⟨a,b⟩,rfl⟩

theorem nodup_words (r m : Nat) : (words r m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    unfold List.Nodup words
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      exact ih.imp fun h e => h (List.cons.inj e).2
    · refine List.Pairwise.imp ?_ (List.nodup_range (n := r))
      intro a b h u hu v hv e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj e).1

/-- Every assignment that pays a demand vector is one of these lists. -/
theorem _root_.Coordination.Denominations.Route.mem_words {ds x i : List Nat} (h : Route ds x i) :
    i ∈ words x.length ds.length := by
  refine Minimax.mem_words.mpr ⟨h.conservation.2,?_⟩
  induction h with
  | done => simp
  | give d a x b _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simp
    · simpa using ih j hj

/-- For every demand vector a probability law on the assignments that pay it. -/
structure Rule (F : Type u) [OrderedField F] (ds : List Nat) (r : Nat) where
  weight : List Nat → List Nat → F
  nonneg : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ i, 0 ≤ weight x i
  total : ∀ x : List Nat, x.length = r → x.sum = ds.sum →
    sum (words r ds.length) (weight x) = 1
  support : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ i, weight x i ≠ 0 → Route ds x i

variable {F : Type u} [OrderedField F] {ds : List Nat} {r : Nat}

namespace Rule

/-- The expectation of `f` over the assignments at `x`. -/
def expect (p : Rule F ds r) (x : List Nat) (f : List Nat → F) : F :=
  sum (words r ds.length) fun i => p.weight x i * f i

/-- The expected number of parts of recipient `j` at `x`. -/
def mean (p : Rule F ds r) (x : List Nat) (j : Nat) : F :=
  p.expect x fun i => (i.count j : F)

/-- Variation in mean at most `ε`. Exchanging `x` and `y` bounds the absolute difference. -/
def Variation (p : Rule F ds r) (ε : F) : Prop :=
  ∀ x y : List Nat, x.length = r → x.sum = ds.sum → y.length = r → y.sum = ds.sum →
    ∀ j : Nat, j < r → x[j]?.getD 0 = y[j]?.getD 0 → p.mean x j ≤ p.mean y j + ε

/-- The law of the part count of recipient `j` at `x`. -/
def law (p : Rule F ds r) (x : List Nat) (j c : Nat) : F :=
  sum (words r ds.length) fun i => if i.count j = c then p.weight x i else 0

section expect
variable (p : Rule F ds r) {x : List Nat} (hx : x.length = r) (sx : x.sum = ds.sum)
include p hx sx

theorem expect_le {f g : List Nat → F} (h : ∀ i, Route ds x i → f i ≤ g i) :
    p.expect x f ≤ p.expect x g := by
  apply sum.le
  intro i _
  by_cases z : p.weight x i = 0
  · rw [z]; grind
  · exact mul_le (h i (p.support x hx sx i z)) (p.nonneg x hx sx i)

theorem expect_congr {f g : List Nat → F} (h : ∀ i, Route ds x i → f i = g i) :
    p.expect x f = p.expect x g :=
  Std.le_antisymm (p.expect_le hx sx fun i r => Std.le_of_eq (h i r))
    (p.expect_le hx sx fun i r => Std.le_of_eq (h i r).symm)

theorem expect_const (c : F) : p.expect x (fun _ => c) = c := by
  unfold expect
  rw [sum.congr (g := fun i => c * p.weight x i) fun _ _ => by grind, sum.mul, p.total x hx sx]
  grind

theorem exists_route : ∃ i, Route ds x i := by
  apply Classical.byContradiction
  intro h
  have := p.expect_le hx sx (f := fun _ => 1) (g := fun _ => 0) fun i hi => (h ⟨i,hi⟩).elim
  rw [p.expect_const hx sx, p.expect_const hx sx] at this
  grind

/-- An expected count below `n` is witnessed by an assignment. -/
theorem exists_small {j n : Nat} (h : p.mean x j < n) : ∃ i, Route ds x i ∧ i.count j < n := by
  apply Classical.byContradiction
  intro no
  have := p.expect_le hx sx (f := fun _ => (n:F)) (g := fun i => (i.count j : F)) fun i hi =>
    cast_le.mpr (Nat.le_of_not_lt fun lt => no ⟨i,hi,lt⟩)
  rw [p.expect_const hx sx] at this
  unfold mean at h
  grind
end expect

theorem expect_add (p : Rule F ds r) (x : List Nat) (f g : List Nat → F) :
    p.expect x (fun i => f i + g i) = p.expect x f + p.expect x g := by
  unfold expect
  rw [← sum.add]
  exact sum.congr fun _ _ => by grind

theorem expect_mul (p : Rule F ds r) (x : List Nat) (c : F) (f : List Nat → F) :
    p.expect x (fun i => c * f i) = c * p.expect x f := by
  unfold expect
  rw [← sum.mul]
  exact sum.congr fun _ _ => by grind

theorem law_nonneg (p : Rule F ds r) {x : List Nat} (hx : x.length = r) (sx : x.sum = ds.sum)
    (j c : Nat) : 0 ≤ p.law x j c :=
  sum.nonneg fun i _ => by
    have := p.nonneg x hx sx i
    split <;> grind

/-- The mean is the mean of the law of the count. -/
theorem law_mean (p : Rule F ds r) (x : List Nat) (j : Nat) :
    sum (List.range (ds.length+1)) (fun c => p.law x j c * (c : F)) = p.mean x j := by
  refine sum.fiber List.nodup_range (words r ds.length) (fun i => i.count j) ?_ (p.weight x)
    (fun c => (c : F))
  intro i hi
  have := (Minimax.mem_words.mp hi).1
  have := List.count_le_length (a := j) (l := i)
  simp only [List.mem_range]
  omega

/-- A rule from weighted lists of assignments, repetitions allowed. -/
def ofList (z : List Nat → List (F × List Nat))
    (nonneg : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ q ∈ z x, 0 ≤ q.1)
    (total : ∀ x : List Nat, x.length = r → x.sum = ds.sum → sum (z x) (·.1) = 1)
    (valid : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ q ∈ z x, Route ds x q.2) :
    Rule F ds r where
  weight x i := sum (z x) fun q => if q.2 = i then q.1 else 0
  nonneg x hx sx i := sum.nonneg fun q hq => by
    have := nonneg x hx sx q hq
    split <;> grind
  total x hx sx := by
    have h := sum.fiber (nodup_words r ds.length) (z x) (·.2)
      (fun q hq => hx ▸ (valid x hx sx q hq).mem_words) (·.1) (fun _ => 1)
    rw [sum.congr (g := fun i => (sum (z x) fun q => if q.2 = i then q.1 else 0) * 1)
      fun _ _ => by grind, h, ← total x hx sx]
    exact sum.congr fun _ _ => by grind
  support x hx sx i h := by
    apply Classical.byContradiction
    intro no
    apply h
    rw [sum.congr (g := fun _ => 0), sum.zero]
    intro q hq
    rw [ite_eq_right]
    rintro rfl
    exact no (valid x hx sx q hq)

theorem ofList_expect (z : List Nat → List (F × List Nat)) (nonneg) (total)
    (valid : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ q ∈ z x, Route ds x q.2)
    {x : List Nat} (hx : x.length = r) (sx : x.sum = ds.sum) (f : List Nat → F) :
    (ofList z nonneg total valid).expect x f = sum (z x) fun q => q.1 * f q.2 :=
  sum.fiber (nodup_words r ds.length) (z x) (·.2)
    (fun q hq => hx ▸ (valid x hx sx q hq).mem_words) (·.1) f

theorem ofList_law (z : List Nat → List (F × List Nat)) (nonneg) (total)
    (valid : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ q ∈ z x, Route ds x q.2)
    {x : List Nat} (hx : x.length = r) (sx : x.sum = ds.sum) (j c : Nat) :
    (ofList z nonneg total valid).law x j c =
      sum (z x) fun q => if q.2.count j = c then q.1 else 0 := by
  have h := ofList_expect z nonneg total valid hx sx (fun i => if i.count j = c then 1 else 0)
  rw [sum.congr (g := fun q => q.1 * if q.2.count j = c then 1 else 0)
    fun _ _ => by split <;> grind, ← h]
  exact sum.congr fun _ _ => by split <;> grind

end Rule

/-! ## Equally likely assignments give a rule over every ordered field -/

theorem inv_nonneg (n : Nat) : (0:F) ≤ 1 / n := by
  by_cases h : n = 0
  · subst h; rw [cast_zero]; grind
  · rw [le_div (cast_pos.mpr (Nat.pos_of_ne_zero h))]; grind

variable {D : Nat}

/-- The rule that draws one of the `D` listed assignments uniformly. -/
def Law.rule (F : Type u) [OrderedField F] (p : Law ds r D) (hD : 0 < D) : Rule F ds r :=
  Rule.ofList (fun x => (p.choices x).map fun i => (1/(D:F),i))
    (fun x _ _ q hq => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
      exact inv_nonneg D)
    (fun x hx sx => by
      have := cast_pos (F := F).mpr hD
      rw [sum.map, sum.const, p.size x hx sx]
      grind)
    (fun x hx sx q hq => by
      obtain ⟨_,h,rfl⟩ := List.mem_map.mp hq
      exact p.valid x hx sx _ h)

theorem Law.rule_mean (p : Law ds r D) (hD : 0 < D) {x : List Nat}
    (hx : x.length = r) (sx : x.sum = ds.sum) (j : Nat) :
    (p.rule F hD).mean x j = (Counts.count j (p.choices x) : F) / D := by
  unfold Rule.mean Law.rule
  rw [Rule.ofList_expect _ _ _ _ hx sx, sum.map, sum.mul, sum.cast]
  unfold Counts.count
  grind

theorem Law.rule_law (p : Law ds r D) (hD : 0 < D) {x : List Nat}
    (hx : x.length = r) (sx : x.sum = ds.sum) (j c : Nat) :
    (p.rule F hD).law x j c =
      sum ((p.choices x).map (·.count j)) fun a => if a = c then 1 / (D:F) else 0 := by
  unfold Law.rule
  rw [Rule.ofList_law _ _ _ _ hx sx, sum.map, sum.map]

/-! ## Couplings with arbitrary weights -/

/-- `π` is a coupling of the laws `μ` and `ν` on `0, …, m`. -/
def Joint (m : Nat) (μ ν : Nat → F) (π : Nat → Nat → F) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧
  (∀ a, a ≤ m → sum (List.range (m+1)) (fun b => π a b) = μ a) ∧
  (∀ b, b ≤ m → sum (List.range (m+1)) (fun a => π a b) = ν b)

/-- The expected distance under `π`. -/
def expense (m : Nat) (π : Nat → Nat → F) : F :=
  sum (List.range (m+1)) fun a => sum (List.range (m+1)) fun b => π a b * (gap a b : F)

/-- The 1-Wasserstein distance of `μ` and `ν` is `t`: the least expense of a coupling. -/
def Wasserstein (m : Nat) (μ ν : Nat → F) (t : F) : Prop :=
  (∃ π, Joint m μ ν π ∧ expense m π = t) ∧ ∀ π, Joint m μ ν π → t ≤ expense m π

private theorem joint_means {m : Nat} {μ ν : Nat → F} {π : Nat → Nat → F} (h : Joint m μ ν π) :
    sum (List.range (m+1)) (fun a => μ a * (a:F)) =
      sum (List.range (m+1)) (fun a => sum (List.range (m+1)) fun b => π a b * (a:F)) ∧
    sum (List.range (m+1)) (fun b => ν b * (b:F)) =
      sum (List.range (m+1)) (fun a => sum (List.range (m+1)) fun b => π a b * (b:F)) := by
  constructor
  · apply sum.congr
    intro a ha
    rw [← h.2.1 a (by simp at ha; omega), sum.mul_right]
  · rw [sum.comm]
    apply sum.congr
    intro b hb
    rw [← h.2.2 b (by simp at hb; omega), sum.mul_right]

/-- No coupling costs less than the difference of the means, in either direction. -/
theorem Joint.lower {m : Nat} {μ ν : Nat → F} {π : Nat → Nat → F} (h : Joint m μ ν π) :
    sum (List.range (m+1)) (fun a => μ a * (a:F)) ≤
      sum (List.range (m+1)) (fun b => ν b * (b:F)) + expense m π ∧
    sum (List.range (m+1)) (fun b => ν b * (b:F)) ≤
      sum (List.range (m+1)) (fun a => μ a * (a:F)) + expense m π := by
  obtain ⟨e₁,e₂⟩ := joint_means h
  rw [e₁, e₂]
  unfold expense
  constructor <;>
  · rw [← sum.add]
    apply sum.le
    intro a _
    rw [← sum.add]
    apply sum.le
    intro b _
    have g₁ : (a:F) ≤ b + gap a b := by rw [← cast_add, cast_le, gap]; omega
    have g₂ : (b:F) ≤ a + gap a b := by rw [← cast_add, cast_le, gap]; omega
    have := mul_le g₁ (h.1 a b)
    have := mul_le g₂ (h.1 a b)
    grind

/-- The probability that the two counts differ is at most the expected distance. -/
theorem Joint.differ {m : Nat} {μ ν : Nat → F} {π : Nat → Nat → F} (h : Joint m μ ν π) :
    sum (List.range (m+1)) (fun a => sum (List.range (m+1)) fun b => if a = b then 0 else π a b) ≤
      expense m π := by
  apply sum.le
  intro a _
  apply sum.le
  intro b _
  have p := h.1 a b
  split
  · next e => subst e; rw [show gap a a = 0 by unfold gap; omega, cast_zero]; grind
  · have g : (1:F) ≤ gap a b := by rw [← cast_one, cast_le, gap]; omega
    have := mul_le g p
    grind

namespace Rule

/-- Variation in 1-Wasserstein distance at most `ε`. -/
def Transport (p : Rule F ds r) (ε : F) : Prop :=
  ∀ x y : List Nat, x.length = r → x.sum = ds.sum → y.length = r → y.sum = ds.sum →
    ∀ j : Nat, j < r → x[j]?.getD 0 = y[j]?.getD 0 →
      ∃ π, Joint ds.length (p.law x j) (p.law y j) π ∧ expense ds.length π ≤ ε

/-- Every coupling costs at least the absolute difference of the expected counts. -/
theorem coupling_lower (p : Rule F ds r) (x y : List Nat) (j : Nat) {π : Nat → Nat → F}
    (h : Joint ds.length (p.law x j) (p.law y j) π) :
    p.mean x j ≤ p.mean y j + expense ds.length π ∧
    p.mean y j ≤ p.mean x j + expense ds.length π := by
  have := h.lower
  rwa [p.law_mean, p.law_mean] at this

theorem Transport.variation {p : Rule F ds r} {ε : F} (h : p.Transport ε) : p.Variation ε := by
  intro x y hx sx hy sy j hj e
  obtain ⟨π,c,le⟩ := h x y hx sx hy sy j hj e
  have := (p.coupling_lower x y j c).1
  grind

end Rule

/-! ## Rational couplings, in the list form, are couplings over every field -/

/-- The weight of a pair in a list of pairs, each with weight `c`. -/
private def spread (z : List (Nat × Nat)) (c : F) (a b : Nat) : F :=
  sum z fun q => if q.1 = a then if q.2 = b then c else 0 else 0

private theorem spread_row {z : List (Nat × Nat)} {m : Nat} (c : F) (a : Nat)
    (h : ∀ q ∈ z, q.2 ≤ m) (f : Nat → F) :
    sum (List.range (m+1)) (fun b => spread z c a b * f b) =
      sum z fun q => if q.1 = a then c * f q.2 else 0 := by
  have e := sum.fiber (List.nodup_range (n := m+1)) z (fun q : Nat × Nat => q.2)
    (fun q hq => List.mem_range.mpr (Nat.lt_succ_of_le (h q hq)))
    (fun q => if q.1 = a then c else 0) f
  refine Eq.trans (sum.congr fun b _ => ?_) (e.trans (sum.congr fun q _ => by split <;> grind))
  congr 1
  apply sum.congr
  intro q _
  split <;> split <;> rfl

private theorem spread_col {z : List (Nat × Nat)} {m : Nat} (c : F) (b : Nat)
    (h : ∀ q ∈ z, q.1 ≤ m) :
    sum (List.range (m+1)) (fun a => spread z c a b) = sum z fun q => if q.2 = b then c else 0 := by
  have e := sum.fiber (List.nodup_range (n := m+1)) z (fun q : Nat × Nat => q.1)
    (fun q hq => List.mem_range.mpr (Nat.lt_succ_of_le (h q hq)))
    (fun q => if q.2 = b then c else 0) (fun _ => 1)
  refine Eq.trans (sum.congr fun a _ => ?_) (e.trans (sum.congr fun q _ => by grind))
  unfold spread
  grind

private theorem copies_part (n : Nat) (xs : List Nat) (f : Nat → F) :
    sum (copies n xs) f = n * sum xs f := by
  induction n with
  | zero => rw [cast_zero]; simp only [copies, List.replicate_zero, List.flatten_nil, sum]; grind
  | succ n ih =>
    unfold copies at *
    rw [List.replicate_succ, List.flatten_cons, sum.append, ih, cast_succ]
    grind

/-- A rational coupling of two lists of `D` counts gives a coupling of their laws. -/
theorem Coupling.joint {xs ys : List Nat} {n m : Nat} {z : List (Nat × Nat)}
    (h : Coupling xs ys n z) (hD : 0 < D) (hx : ∀ a ∈ xs, a ≤ m) (hy : ∀ a ∈ ys, a ≤ m) :
    ∃ π : Nat → Nat → F,
      Joint m (fun c => sum xs fun a => if a = c then 1/(D:F) else 0)
        (fun c => sum ys fun a => if a = c then 1/(D:F) else 0) π ∧
      expense m π = (cost z : F) / (n * D : Nat) := by
  obtain ⟨hn,h₁,h₂⟩ := h
  have mem (xs : List Nat) (a : Nat) (ha : a ∈ copies n xs) : a ∈ xs := by
    unfold copies at ha
    obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp ha
    rwa [(List.mem_replicate.mp hl).2] at ha
  have b₁ : ∀ q ∈ z, q.1 ≤ m := fun q hq =>
    hx _ (mem xs _ (h₁.mem_iff.mp (List.mem_map_of_mem hq)))
  have b₂ : ∀ q ∈ z, q.2 ≤ m := fun q hq =>
    hy _ (mem ys _ (h₂.mem_iff.mp (List.mem_map_of_mem hq)))
  have pn := cast_pos (F := F).mpr hn
  have pD := cast_pos (F := F).mpr hD
  have scale : (n:F) * (1 / ((n*D : Nat):F)) = 1 / (D:F) := by rw [cast_mul]; grind
  have marg (xs : List Nat) (c : Nat) :
      sum (copies n xs) (fun a => if a = c then 1/((n*D:Nat):F) else 0) =
        sum xs fun a => if a = c then 1/(D:F) else 0 := by
    rw [copies_part, ← sum.mul]
    apply sum.congr
    intro a _
    split
    · exact scale
    · grind
  refine ⟨spread z (1/((n*D:Nat):F)), ⟨?_,?_,?_⟩, ?_⟩
  · intro a b
    apply sum.nonneg
    intro q _
    have := inv_nonneg (F := F) (n*D)
    split
    · split <;> grind
    · grind
  · intro a _
    have e := spread_row (1/((n*D:Nat):F)) a b₂ (fun _ => 1)
    rw [sum.congr (g := fun b => spread z (1/((n*D:Nat):F)) a b * 1) fun _ _ => by grind, e,
      show (fun c => sum xs fun a => if a = c then 1/(D:F) else 0) a = _ from (marg xs a).symm,
      ← sum.perm h₁, sum.map]
    apply sum.congr
    intro q _
    split <;> grind
  · intro b _
    rw [spread_col _ b b₁, show (fun c => sum ys fun a => if a = c then 1/(D:F) else 0) b = _ from
      (marg ys b).symm, ← sum.perm h₂, sum.map]
  · unfold expense
    rw [sum.congr fun a _ => spread_row (1/((n*D:Nat):F)) a b₂ (fun b => (gap a b : F))]
    rw [sum.comm]
    rw [sum.congr (g := fun q => (1/((n*D:Nat):F)) * (gap q.1 q.2 : F))]
    · rw [sum.mul, sum.cast]
      unfold cost
      grind
    · intro q hq
      exact sum.single List.nodup_range (List.mem_range.mpr (Nat.lt_succ_of_le (b₁ q hq)))
        (fun a => (1/((n*D:Nat):F)) * (gap a q.2 : F))

private theorem count_bound (p : Law ds r D) {x : List Nat} (hx : x.length = r)
    (sx : x.sum = ds.sum) (j : Nat) : ∀ a ∈ (p.choices x).map (·.count j), a ≤ ds.length := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact (p.valid x hx sx i hi).conservation.2 ▸ List.count_le_length

theorem TransportBudget.rule {p : Law ds r D} {w : Nat} (h : TransportBudget p w) (hD : 0 < D) :
    (p.rule F hD).Transport ((w:F)/D) := by
  intro x y hx sx hy sy j hj e
  obtain ⟨n,z,hz,le⟩ := h x y hx sx hy sy j hj e
  obtain ⟨π,hπ,eq⟩ := hz.joint (F := F) hD (count_bound p hx sx j) (count_bound p hy sy j)
  refine ⟨π,?_,?_⟩
  · rwa [show (p.rule F hD).law x j = _ from funext (p.rule_law hD hx sx j),
      show (p.rule F hD).law y j = _ from funext (p.rule_law hD hy sy j)]
  · have pn := cast_pos (F := F).mpr hz.1
    have pD := cast_pos (F := F).mpr hD
    have pnD := cast_pos (F := F).mpr (Nat.mul_pos hz.1 hD)
    have le' := cast_le (F := F).mpr le
    rw [cast_mul] at le'
    rw [eq, div_le pnD, cast_mul]
    have : (n:F) * D * (w/D) = n * w := by grind
    rwa [this]

/-- Rounding with one offset attains the least cost over all couplings, not only rational ones:
the distance of the two laws is the difference of the two targets. -/
theorem GridLaw.wasserstein {p : Law ds r D} {f : List Nat → Nat → Nat} (g : GridLaw p f)
    (hD : 0 < D) (x y : List Nat) (hx : x.length = r) (sx : x.sum = ds.sum)
    (hy : y.length = r) (sy : y.sum = ds.sum) (j : Nat) (hj : j < r)
    (eq : x[j]?.getD 0 = y[j]?.getD 0) :
    Wasserstein ds.length ((p.rule F hD).law x j) ((p.rule F hD).law y j)
      ((gap (f x j) (f y j) : F) / D) := by
  obtain ⟨⟨⟨z,hz,hc⟩,_⟩,e⟩ := g.distance hD x y hx sx hy sy j hj eq
  have pD := cast_pos (F := F).mpr hD
  constructor
  · obtain ⟨π,hπ,he⟩ := hz.joint (F := F) hD (count_bound p hx sx j) (count_bound p hy sy j)
    refine ⟨π,?_,?_⟩
    · rwa [show (p.rule F hD).law x j = _ from funext (p.rule_law hD hx sx j),
        show (p.rule F hD).law y j = _ from funext (p.rule_law hD hy sy j)]
    · rw [he, hc, Nat.one_mul]
  · intro π h
    have low := (p.rule F hD).coupling_lower x y j h
    rw [p.rule_mean hD hx sx, p.rule_mean hD hy sy] at low
    rw [← e, div_le pD]
    generalize expense ds.length π = c at low ⊢
    generalize Counts.count j (p.choices x) = a at low ⊢
    generalize Counts.count j (p.choices y) = b at low ⊢
    obtain ⟨l₁,l₂⟩ := low
    rw [div_le pD] at l₁ l₂
    have ea : (D:F) * (a/D + c) = a + D*c := by grind
    have eb : (D:F) * (b/D + c) = b + D*c := by grind
    rw [eb] at l₁
    rw [ea] at l₂
    unfold gap
    rcases Nat.le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, cast_sub h]; grind
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, cast_sub h]; grind

end Coordination.Denominations.Minimax
