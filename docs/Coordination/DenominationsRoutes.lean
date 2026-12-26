import Coordination.DenominationsModel

/-! From numbers of twos to the recipient of each individual part. -/
namespace Coordination.Denominations.Minimax

/-- Twos first, followed by all the units. -/
def parts (B d : Nat) : List Nat :=
  List.replicate d 2 ++ List.replicate (B - 2*d) 1

theorem parts_sum {B d : Nat} (h : 2*d ≤ B) : (parts B d).sum = B := by
  simp [parts, List.sum_replicate_nat]
  omega

theorem parts_length {B d : Nat} (h : 2*d ≤ B) : (parts B d).length = B - d := by
  simp [parts]
  omega

theorem parts_positive (B d : Nat) : Counts.positive (parts B d) := by
  intro n hn
  simp [parts] at hn
  omega

/-- Expand multiplicities into recipient indices, starting at index k. -/
private def labels (k : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => List.replicate n k ++ labels (k+1) ns

private def remaining (q : Nat) (x z : List Nat) : List Nat :=
  List.zipWith (fun u n => u - q*n) x z

/-- Assign the twos according to z, then use units for the residual demand. -/
def assign (x z : List Nat) : List Nat :=
  labels 0 z ++ labels 0 (remaining 2 x z)

private theorem labels_count (z : List Nat) (k j : Nat) :
    (labels k z).count j = if k ≤ j then z[j-k]?.getD 0 else 0 := by
  induction z generalizing k with
  | nil => simp [labels]
  | cons n ns ih =>
    rw [labels, List.count_append, List.count_replicate, ih]
    by_cases h : k = j
    · subst k
      simp [Nat.not_succ_le_self]
    by_cases h' : k < j
    · rw [ite_eq_left (show k+1 ≤ j by omega), ite_eq_left (by omega : k ≤ j),
        show j-k = (j-(k+1))+1 by omega]
      simp [h]
    · simp [h, show ¬k+1 ≤ j by omega, show ¬k ≤ j by omega]

/-- Prepend n parts of size q, all going to recipient a.length. -/
private theorem give_block (q n : Nat) (a : List Nat) (u : Nat) (b : List Nat)
    {ds i : List Nat} (rest : Route ds (a ++ u :: b) i) :
    Route (List.replicate n q ++ ds) (a ++ (q*n + u) :: b)
      (List.replicate n a.length ++ i) := by
  induction n with
  | zero => simpa using rest
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      Nat.mul_succ, Nat.add_comm (q*n) q, Nat.add_assoc]
    exact .give _ _ _ _ ih

/-- Install a whole size class by induction over recipients. The prefix a
has already been adjusted for this size class. -/
private theorem give_class (q : Nat) (a x z : List Nat) {ds i : List Nat}
    (hz : z.length = x.length)
    (hc : ∀ j : Nat, j < x.length → q*z[j]?.getD 0 ≤ x[j]?.getD 0)
    (rest : Route ds (a ++ remaining q x z) i) :
    Route (List.replicate z.sum q ++ ds) (a ++ x) (labels a.length z ++ i) := by
  induction x generalizing a z with
  | nil =>
    have : z = [] := by simpa using hz
    subst z
    simpa [labels, remaining] using rest
  | cons u us ih =>
    cases z with
    | nil => simp at hz
    | cons n ns =>
      have h : q*n ≤ u := by simpa using hc 0 (by simp)
      have tail := ih (a ++ [u - q*n]) ns (by simpa using hz)
        (fun j hj => by simpa using hc (j+1) (by simpa using hj))
        (by simpa [remaining] using rest)
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        List.append_assoc, List.cons_append, List.nil_append] at tail
      have block := give_block q n a (u - q*n) us tail
      rw [Nat.add_sub_of_le h, ← List.append_assoc, List.replicate_append_replicate,
        ← List.append_assoc] at block
      simpa only [List.sum_cons, labels] using block

private theorem units_route (x : List Nat) :
    Route (List.replicate x.sum 1) x (labels 0 x) := by
  have empty : (remaining 1 x x).sum = 0 := by
    induction x with
    | nil => rfl
    | cons u us ih => simpa [remaining] using ih
  simpa using give_class 1 [] x x rfl (by simp) (Route.done _ empty)

theorem assign_spec {B d : Nat} {x z : List Nat}
    (hz : z.length = x.length) (hd : z.sum = d) (hB : x.sum = B)
    (hc : ∀ j : Nat, j < x.length → z[j]?.getD 0 ≤ x[j]?.getD 0 / 2) :
    Route (parts B d) x (assign x z) ∧
      ∀ j : Nat, j < x.length → (assign x z).count j = x[j]?.getD 0 - z[j]?.getD 0 := by
  constructor
  · have h := give_class 2 [] x z hz (fun j hj => by have := hc j hj; omega)
      (units_route (remaining 2 x z))
    have total := h.conservation.1
    simp only [List.sum_append, List.sum_replicate_nat, List.nil_append, hd, hB] at total
    have hu : (remaining 2 x z).sum = B - 2*d := by omega
    simpa only [parts, assign, hd, hu, List.nil_append, List.length_nil] using h
  · intro j hj
    have hj' : j < z.length := by omega
    have cap := hc j hj
    simp only [assign, List.count_append, labels_count, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, remaining, List.getElem?_zipWith, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hj', Option.getD_some] at cap ⊢
    omega

end Coordination.Denominations.Minimax
