import Std

/-! # Ordered fields

A total ordered field, stated by its axioms. `Rat` is an instance; the reals
satisfy the same axioms. Subtraction, division, strict order and numerals are
derived, and the instances for Lean's `grind` give linear arithmetic. -/
namespace Coordination.Denominations.Minimax

universe u

class OrderedField (F : Type u) extends Add F, Mul F, Neg F, Inv F, LE F where
  zero : F
  one : F
  add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  add_zero : ∀ a : F, a + zero = a
  add_neg : ∀ a : F, a + -a = zero
  mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  mul_one : ∀ a : F, a * one = a
  mul_add : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : F, a ≠ zero → a * a⁻¹ = one
  inv_zero : zero⁻¹ = zero
  le_trans : ∀ a b c : F, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : F, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  add_le_add : ∀ a b c : F, a ≤ b → a + c ≤ b + c
  mul_nonneg : ∀ a b : F, zero ≤ a → zero ≤ b → zero ≤ a * b

instance : OrderedField Rat where
  zero := 0
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  add_neg a := by grind
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_one := Rat.mul_one
  mul_add := Rat.mul_add
  zero_ne_one := by decide
  mul_inv := Rat.mul_inv_cancel
  inv_zero := Rat.inv_zero
  le_trans _ _ _ := Rat.le_trans
  le_antisymm _ _ := Rat.le_antisymm
  le_total _ _ := Rat.le_total
  add_le_add a b c h := by grind
  mul_nonneg _ _ := Rat.mul_nonneg

namespace OrderedField
variable {F : Type u} [OrderedField F]

/-- The canonical image of a natural number. -/
def ofNat (F : Type u) [OrderedField F] : Nat → F
  | 0 => zero
  | n+1 => ofNat F n + one

instance : NatCast F := ⟨ofNat F⟩
instance (n : Nat) : OfNat F n := ⟨ofNat F n⟩
instance : Sub F := ⟨fun a b => a + -b⟩
instance : Div F := ⟨fun a b => a * b⁻¹⟩
instance : LT F := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

private theorem zero_eq : (0 : F) = zero := rfl
private theorem zadd (a : F) : (zero : F) + a = a := by
  rw [add_comm]; exact add_zero a
private theorem one_eq : (1 : F) = one := zadd _
private theorem neg_add (a : F) : -a + a = 0 := by rw [add_comm]; exact add_neg a
private theorem cancel {a b c : F} (h : a + c = b + c) : a = b := by
  have e := congrArg (· + -c) h
  have z (x : F) : x + c + -c = x := by rw [add_assoc, add_neg]; exact add_zero x
  simpa only [z] using e
private theorem mzero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = (0 : F) + a * 0 := by
    rw [← mul_add]
    exact (congrArg (a * ·) (add_zero zero)).trans (zadd _).symm
  exact cancel h

/-- Integer images, needed by the instances for `grind` alone. -/
def ofInt (F : Type u) [OrderedField F] : Int → F
  | .ofNat n => ofNat F n
  | .negSucc n => -ofNat F (n+1)

private theorem neg_neg (a : F) : - -a = a := by
  apply cancel (c := -a)
  rw [neg_add, add_neg]
  rfl

private theorem neg_zero : -(0 : F) = 0 := by
  apply cancel (c := 0)
  exact (neg_add _).trans (add_zero _).symm

private theorem ofInt_neg (i : Int) : ofInt F (-i) = -ofInt F i := by
  match i with
  | .ofNat 0 => exact neg_zero.symm
  | .ofNat (n+1) => rfl
  | .negSucc n => exact (neg_neg _).symm

private theorem neg_mul (a b : F) : -a * b = -(a*b) := by
  apply cancel (c := a*b)
  rw [neg_add, mul_comm (-a), mul_comm a, ← mul_add, neg_add]
  exact mzero b

def pow (a : F) : Nat → F
  | 0 => 1
  | n+1 => pow a n * a

def zpow (a : F) : Int → F
  | .ofNat n => pow a n
  | .negSucc n => (pow a (n+1))⁻¹

private theorem mul_inv_one {a b : F} (h : a * b = 1) : a = b⁻¹ := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mzero] at h
    exact zero_ne_one (h.trans one_eq)
  have e := congrArg (· * b⁻¹) h
  have hb' := (mul_inv b hb).trans one_eq.symm
  have m1 (x : F) : x * 1 = x := (congrArg (x * ·) one_eq).trans (mul_one x)
  simp only [mul_assoc, hb', m1] at e
  rw [e, mul_comm, m1]

private theorem inv_inv (a : F) : a⁻¹⁻¹ = a := by
  by_cases h : a = 0
  · subst h
    have z : (0 : F)⁻¹ = 0 := inv_zero
    rw [z, z]
  · exact (mul_inv_one ((mul_inv a h).trans one_eq.symm)).symm

private theorem inv_one : (1 : F)⁻¹ = 1 :=
  (mul_inv_one ((congrArg ((1:F) * ·) one_eq).trans (mul_one _))).symm

instance : Lean.Grind.Field F where
  npow := ⟨pow⟩
  zpow := ⟨zpow⟩
  nsmul := ⟨fun n a => (n : F) * a⟩
  zsmul := ⟨fun i a => ofInt F i * a⟩
  intCast := ⟨ofInt F⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one a := (congrArg (a * ·) one_eq).trans (mul_one a)
  left_distrib := mul_add
  zero_mul a := by rw [mul_comm]; exact mzero a
  mul_zero := mzero
  one_mul a := (mul_comm _ _).trans ((congrArg (a * ·) one_eq).trans (mul_one a))
  right_distrib a b c := by rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
  mul_comm := mul_comm
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofNat F n + one = ofNat F n + 1
    rw [one_eq]
  neg_add_cancel := neg_add
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    change ofInt F (-i) * a = -(ofInt F i * a)
    rw [ofInt_neg, neg_mul]
  intCast_neg := ofInt_neg
  div_eq_mul_inv _ _ := rfl
  zero_ne_one h := zero_ne_one (h.trans one_eq)
  inv_zero := inv_zero
  mul_inv_cancel h := (mul_inv _ h).trans one_eq.symm
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a i := by
    match i with
    | .ofNat 0 => exact inv_one.symm
    | .ofNat (n+1) => rfl
    | .negSucc n => exact (inv_inv _).symm

instance : Std.IsLinearOrder F where
  le_refl a := (le_total a a).elim id id
  le_trans := le_trans
  le_antisymm := le_antisymm
  le_total := le_total

instance : Std.LawfulOrderLT F := ⟨fun _ _ => Iff.rfl⟩

instance : Lean.Grind.OrderedAdd F where
  add_le_left_iff {a b} c := by
    refine ⟨add_le_add a b c, fun h => ?_⟩
    have e := add_le_add _ _ (-c) h
    have z (x : F) : x + c + -c = x := by rw [add_assoc, add_neg]; exact add_zero x
    rwa [z, z] at e

private theorem sub_le {a b : F} : a ≤ b ↔ 0 ≤ b - a := by
  have e₁ : 0 + a = a := by grind
  have e₂ : b - a + a = b := by grind
  constructor
  · intro h
    have := add_le_add _ _ (-a) h
    rwa [add_neg] at this
  · intro h
    have := add_le_add _ _ a h
    rwa [e₁, e₂] at this

private theorem mul_pos {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hd : 0 ≤ b - a := sub_le.mp h.1
  have m : 0 ≤ c * (b-a) := mul_nonneg c (b-a) hc.1 hd
  have e : c * b - c * a = c * (b-a) := by grind
  refine ⟨sub_le.mpr (e ▸ m), fun bad => h.2 ?_⟩
  have bad' := add_le_add _ _ (-(c*a)) bad
  rw [add_neg] at bad'
  have z : c * (b-a) = 0 := by
    apply le_antisymm _ _ _ m
    rw [← e]; exact bad'
  have hne : c ≠ 0 := by rintro rfl; exact hc.2 hc.1
  have eq : b = a := by grind
  rw [eq]; exact (le_total a a).elim id id

instance : Lean.Grind.OrderedRing F where
  zero_lt_one := by
    have nn : (0 : F) ≤ 1 := by
      rcases le_total (0:F) 1 with h | h
      · exact h
      · have g : (0:F) ≤ -1 := by
          have := sub_le.mp h
          rwa [show (0:F) - 1 = -1 by grind] at this
        have := mul_nonneg _ _ g g
        change 0 ≤ (-1:F) * -1 at this
        rwa [show (-1:F) * -1 = 1 by grind] at this
    refine ⟨nn, fun h => ?_⟩
    exact zero_ne_one ((le_antisymm _ _ nn h).trans one_eq)
  mul_lt_mul_of_pos_left := mul_pos
  mul_lt_mul_of_pos_right h hc := by
    rw [mul_comm _ _, mul_comm (b := _)]
    simpa only [mul_comm] using mul_pos h hc

theorem cast_zero : ((0 : Nat) : F) = 0 := rfl
theorem cast_one : ((1 : Nat) : F) = 1 := rfl
theorem cast_succ (n : Nat) : ((n+1 : Nat) : F) = n + 1 := by
  change ofNat F n + one = _
  rw [one_eq]; rfl
theorem cast_add (m n : Nat) : ((m+n : Nat) : F) = m + n := by
  induction n with
  | zero => rw [cast_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, cast_succ, ih, cast_succ]; grind
theorem cast_mul (m n : Nat) : ((m*n : Nat) : F) = m * n := by
  induction n with
  | zero => rw [Nat.mul_zero, cast_zero]; grind
  | succ n ih => rw [Nat.mul_succ, cast_add, ih, cast_succ]; grind
theorem cast_nonneg (n : Nat) : (0 : F) ≤ n := by
  induction n with
  | zero => rw [cast_zero]; grind
  | succ n ih => rw [cast_succ]; grind
theorem cast_le {m n : Nat} : (m : F) ≤ n ↔ m ≤ n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    have e : m = n + (m-n-1) + 1 := by omega
    rw [e, cast_succ, cast_add] at h
    have := cast_nonneg (F := F) (m-n-1)
    grind
  · intro h
    rw [← Nat.add_sub_of_le h, cast_add]
    have := cast_nonneg (F := F) (n-m)
    grind
theorem cast_lt {m n : Nat} : (m : F) < n ↔ m < n := by
  have := cast_le (F := F) (m := n) (n := m)
  grind
theorem cast_pos {n : Nat} : (0 : F) < n ↔ 0 < n := cast_lt (m := 0)
theorem cast_inj {m n : Nat} (h : (m : F) = n) : m = n := by
  have a := cast_le (F := F) (m := m) (n := n)
  have b := cast_le (F := F) (m := n) (n := m)
  grind
theorem cast_sub {m n : Nat} (h : n ≤ m) : ((m-n : Nat) : F) = m - n := by
  have := cast_add (F := F) (m-n) n
  rw [Nat.sub_add_cancel h] at this
  grind

theorem nonneg_mul {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg a b ha hb
theorem mul_le {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have := nonneg_mul hc (show 0 ≤ b-a by grind)
  grind
theorem mul_div {a c : F} (hc : 0 < c) : c * (a / c) = a := by grind
theorem le_of_mul {a b c : F} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply Classical.byContradiction
  intro k
  have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) hc
  grind
theorem div_le {a b c : F} (hc : 0 < c) : a / c ≤ b ↔ a ≤ c * b := by
  have e := mul_div (a := a) hc
  refine ⟨fun h => e ▸ mul_le h (Std.le_of_lt hc), fun h => le_of_mul hc (e.symm ▸ h)⟩
theorem le_div {a b c : F} (hc : 0 < c) : b ≤ a / c ↔ c * b ≤ a := by
  have e := mul_div (a := a) hc
  refine ⟨fun h => ?_, fun h => le_of_mul hc (e.symm ▸ h)⟩
  have := mul_le h (Std.le_of_lt hc)
  rwa [e] at this
end OrderedField

/-- The sum of `f` over a finite list. -/
def sum {F : Type u} [OrderedField F] {α : Type v} (l : List α) (f : α → F) : F :=
  match l with
  | [] => 0
  | a :: l => f a + sum l f

namespace sum
open OrderedField
variable {F : Type u} [OrderedField F] {α : Type v} {β : Type w}

theorem eq_foldr (l : List α) (f : α → F) : sum l f = l.foldr (fun a s => f a + s) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum, ih, List.foldr_cons]

theorem congr {l : List α} {f g : α → F} (h : ∀ a ∈ l, f a = g a) : sum l f = sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum, sum, h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem le {l : List α} {f g : α → F} (h : ∀ a ∈ l, f a ≤ g a) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [sum]; grind
theorem zero (l : List α) : sum l (fun _ => (0:F)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum, ih]; grind
theorem nonneg {l : List α} {f : α → F} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ sum l f := by
  have := le h; rwa [zero] at this
theorem add (l : List α) (f g : α → F) : sum l (fun a => f a + g a) = sum l f + sum l g := by
  induction l with
  | nil => simp only [sum]; grind
  | cons a l ih => simp only [sum, ih]; grind
theorem mul (l : List α) (c : F) (f : α → F) : sum l (fun a => c * f a) = c * sum l f := by
  induction l with
  | nil => simp only [sum]; grind
  | cons a l ih => simp only [sum, ih]; grind
theorem mul_right (l : List α) (c : F) (f : α → F) : sum l (fun a => f a * c) = sum l f * c := by
  induction l with
  | nil => simp only [sum]; grind
  | cons a l ih => simp only [sum, ih]; grind
theorem sub (l : List α) (f g : α → F) : sum l (fun a => f a - g a) = sum l f - sum l g := by
  induction l with
  | nil => simp only [sum]; grind
  | cons a l ih => simp only [sum, ih]; grind
theorem append (l m : List α) (f : α → F) : sum (l ++ m) f = sum l f + sum m f := by
  induction l with
  | nil => simp only [sum, List.nil_append]; grind
  | cons a l ih => simp only [sum, List.cons_append, ih]; grind
theorem map (l : List α) (h : α → β) (f : β → F) : sum (l.map h) f = sum l (fun a => f (h a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, sum, ih]
theorem perm {l m : List α} (h : l.Perm m) (f : α → F) : sum l f = sum m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sum, ih]
  | swap => simp only [sum]; grind
  | trans _ _ a b => exact a.trans b
theorem comm (l : List α) (m : List β) (f : α → β → F) :
    sum l (fun a => sum m (f a)) = sum m (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil => simp only [sum, zero]
  | cons a l ih => simp only [sum, ih, add]
theorem const (l : List α) (c : F) : sum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp only [sum, List.length_nil, cast_zero]; grind
  | cons a l ih => rw [sum, ih, List.length_cons, cast_succ]; grind
theorem cast (l : List α) (f : α → Nat) : sum l (fun a => (f a : F)) = ((l.map f).sum : Nat) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum, ih, List.map_cons, List.sum_cons, cast_add]

/-- A sum with one nonzero term. -/
theorem single [DecidableEq α] {l : List α} (nd : l.Nodup) {a : α} (ha : a ∈ l) (c : α → F) :
    sum l (fun b => if a = b then c b else 0) = c a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨nb,nl⟩ := List.nodup_cons.mp nd
    rw [sum]
    by_cases h : a = b
    · subst h
      rw [ite_eq_left rfl, congr (g := fun _ => 0) fun b hb => ite_eq_right (by rintro rfl; exact nb hb), zero]
      grind
    · rw [ite_eq_right h, ih nl ((List.mem_cons.mp ha).resolve_left h)]
      grind

/-- Group a list by the value of `g`. -/
theorem fiber [DecidableEq β] {m : List β} (nd : m.Nodup) (l : List α) (g : α → β)
    (hg : ∀ a ∈ l, g a ∈ m) (f : α → F) (h : β → F) :
    sum m (fun b => sum l (fun a => if g a = b then f a else 0) * h b) =
      sum l (fun a => f a * h (g a)) := by
  induction l with
  | nil =>
    simp only [sum]
    rw [congr (g := fun _ => 0) fun b _ => by grind, zero]
  | cons a l ih =>
    simp only [sum]
    rw [← ih fun b hb => hg b (by simp [hb]), ← single nd (hg a (by simp)) (fun b => f a * h b), ← add]
    apply congr
    intro b _
    split <;> grind

end sum
end Coordination.Denominations.Minimax
