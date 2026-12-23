namespace AuditProbe.Clean

/-! Statements `olean-audit` must leave alone, with every check on. From Aurora's `clean_probe`. -/

-- Reflexivity and transitivity of a defined relation.
def Extends (a b : List Nat) : Prop := ∃ t, b = a ++ t
theorem Extends.refl (a : List Nat) : Extends a a := ⟨[], by simp⟩
theorem Extends.trans {a b c : List Nat} (h : Extends a b) (k : Extends b c) : Extends a c := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨u, rfl⟩ := k
  exact ⟨t ++ u, by simp⟩

-- An inductive relation with a diamond property: two premises that share a source.
inductive Red : Nat → Nat → Prop where
  | refl (a : Nat) : Red a a
  | dec (a : Nat) : Red (a + 1) a
theorem Red.diamond {a b c : Nat} (h : Red a b) (k : Red a c) : ∃ d, Red b d ∧ Red c d := by
  cases h with
  | refl => exact ⟨c, k, Red.refl c⟩
  | dec b =>
    cases k with
    | refl => exact ⟨b, Red.refl b, Red.dec b⟩
    | dec => exact ⟨b, Red.refl b, Red.refl b⟩

-- An invariant with an initial state and a preserving step.
def Inv (s : Nat × Nat) : Prop := s.1 ≤ s.2
def step (s : Nat × Nat) : Nat × Nat := (s.1, s.2 + 1)
theorem inv_init : Inv (0, 0) := Nat.le_refl 0
theorem step_preserves (s : Nat × Nat) (h : Inv s) : Inv (step s) := by
  unfold Inv at *; unfold step; simp; omega
theorem step_kat : step (1, 2) = (1, 3) := rfl

-- A proof-carrying record built by a real function, and a statement about what it builds.
structure Bounded where
  val : Nat
  ok : val < 100
def clamp (n : Nat) : Bounded := ⟨n % 100, Nat.mod_lt n (by decide)⟩
theorem clamp_idem (n : Nat) : (clamp (clamp n).val).val = (clamp n).val := by
  unfold clamp; simp

-- Two premises with no single producer, proved together by a consumer.
def IsEven (n : Nat) : Prop := n % 2 = 0
def IsBig (n : Nat) : Prop := 10 ≤ n
def half (n : Nat) : Nat := n / 2
theorem half_big (n : Nat) (h : IsEven n) (k : IsBig n) : 5 ≤ half n := by
  unfold IsEven at h; unfold IsBig at k; unfold half; omega
theorem half_twelve : 5 ≤ half 12 :=
  half_big 12 (rfl : 12 % 2 = 0) (by unfold IsBig; decide)

-- A predicate on lists established on a non-empty list.
def Sorted (xs : List Nat) : Prop := ∀ i j, i < j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0
def firstLeLast (xs : List Nat) : Bool := xs.getD 0 0 ≤ xs.getD (xs.length - 1) 0
theorem sorted_pair : Sorted [1, 2] := by
  intro i j hij hj
  have hj' : j < 2 := hj
  have hi : i = 0 := by omega
  have hj2 : j = 1 := by omega
  subst hi; subst hj2; decide
theorem sorted_first_le_last (xs : List Nat) (h : Sorted xs) (hne : 1 < xs.length) :
    firstLeLast xs = true := by
  unfold firstLeLast
  have := h 0 (xs.length - 1) (by omega) (by omega)
  simpa using this

-- A premise discharged through a `have`.
def Fits (n : Nat) : Prop := n < 256
def low (n : Nat) : Nat := n % 256
theorem low_of_fits (n : Nat) (h : Fits n) : low n = n := Nat.mod_eq_of_lt h
theorem low_low (n : Nat) : low (low n) = low n := by
  have h : Fits (low n) := Nat.mod_lt n (by decide)
  exact low_of_fits _ h

-- A predicate established of the empty list and carried from a list to a longer one.
def AllEven (xs : List Nat) : Prop := ∀ x ∈ xs, x % 2 = 0
def halves (xs : List Nat) : List Nat := xs.map (· / 2)
theorem AllEven.nil : AllEven [] := fun _ h => nomatch h
theorem AllEven.cons {x : Nat} {xs : List Nat} (hx : x % 2 = 0) (h : AllEven xs) : AllEven (x :: xs) :=
  fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hx) (h y)
theorem halves_double (xs : List Nat) (h : AllEven xs) : (halves xs).map (2 * ·) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [halves, List.map_cons, List.cons.injEq] at *
    exact ⟨by omega, this⟩

-- An equation about a function called `safe`, by unfolding it.
def safe (n : Nat) : Bool := n < 10
theorem succ_safe (n : Nat) : safe (n + 1) = decide (n + 1 < 10) := rfl

-- What a conjunct says of every value establishes the predicate.
def Below (n k : Nat) : Prop := n ≤ k
theorem below_all (n : Nat) : 0 ≤ n ∧ ∀ k, n ≤ k → Below n k := ⟨Nat.zero_le n, fun _ h => h⟩
theorem below_double (n k : Nat) (h : Below n k) : 2 * n ≤ 2 * k := Nat.mul_le_mul_left 2 h

-- A predicate with a test that decides it.
def Square (n : Nat) : Prop := ∃ k, k < n + 1 ∧ k * k = n
def isSquare (n : Nat) : Bool := (List.range (n + 1)).any fun k => k * k == n
theorem isSquare_iff (n : Nat) : isSquare n = true ↔ Square n := by
  simp [isSquare, Square]
theorem square_mul (n : Nat) (h : Square n) : ∃ k, k * k = n := h.imp fun _ h => h.2

-- A premise about a record's field, for a record that is built.
structure Order where
  le : Nat → Nat → Prop
  refl : ∀ a, le a a
def natOrder : Order := ⟨(· ≤ ·), Nat.le_refl⟩
theorem natOrder_le (a : Nat) : natOrder.le a a := Nat.le_refl a
theorem Order.le_of_eq (o : Order) {a b c : Nat} (h : o.le a b) (e : b = c) : o.le a c := e ▸ h

-- A family over a one-point type is not one trivial instance.
def Dominates {ι : Type} (x y : ι → Nat) : Prop := ∀ i, x i ≤ y i
theorem dominates_unit (n k : Nat) : Dominates (fun _ : Unit => n) (fun _ => n + k) :=
  fun _ => Nat.le_add_right n k
theorem dominates_double {ι : Type} (x y : ι → Nat) (h : Dominates x y) (i : ι) : 2 * x i ≤ 2 * y i :=
  Nat.mul_le_mul_left 2 (h i)

-- A collision among the inputs that were hashed.
def CollidesIn (H : List Nat → Fin 7) (qs : List (List Nat)) : Prop :=
  ∃ a b, a ∈ qs ∧ b ∈ qs ∧ a ≠ b ∧ H a = H b
theorem opening_unique_among (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) :
    a = b ∨ CollidesIn H [a, b] :=
  if e : a = b then .inl e else .inr ⟨a, b, by simp, by simp, e, h⟩

-- An injective encoding into more bits.
def Injects (e : BitVec 64 → BitVec 64 × BitVec 64) : Prop := ∀ x y, e x = e y → x = y
theorem pad_injects : Injects fun x => (x, 0) := fun _ _ h => (Prod.mk.inj h).1
theorem decode_unique (e : BitVec 64 → BitVec 64 × BitVec 64) (h : Injects e) (x y : BitVec 64)
    (hxy : (e x).1 = (e y).1 ∧ (e x).2 = (e y).2) : x = y := h x y (Prod.ext hxy.1 hxy.2)

end AuditProbe.Clean
