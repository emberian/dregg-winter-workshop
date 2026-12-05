import Dsig.Hypergraph.Ir

/-! # `Dsig.Hypergraph.Terms`: the port polynomials of each operation in closed form

`portVal (op.terms pl) ins k` is the sum of the monomials of port `k` (Rust `for_each_term`).
These lemmas evaluate it for every polynomial operation:

* `portVal_const`, `portVal_add`, `portVal_scale`, `portVal_mul`;
* `portVal_matVec`: port `i` of `MatVec r c` is `Σ_j M[i c + j] x_j`;
* `portVal_varMatVec`, `portVal_varMatVec_t`: `Σ_j M[i c + j] v_j` and `Σ_i M[i c + j] v_i`;
* `portVal_outer`: port `i c + j` of `Outer r c` is `a_i b_j`;
* `portVal_rankOneUpdate`: port `i d + j` is `alpha S[i d + j] + u_i k_j`.

Generators state what their edges compute through these, not through the term lists.
-/
namespace Dsig.Hypergraph

open Dsig.Piop

set_option autoImplicit false

@[simp] theorem fadd_zero (a : Fp61) : Fp61.add a Fp61.zero = a := LawfulCommRing.add_zero a
@[simp] theorem fzero_add (a : Fp61) : Fp61.add Fp61.zero a = a := LawfulCommRing.zero_add a
@[simp] theorem fmul_zero (a : Fp61) : Fp61.mul a Fp61.zero = Fp61.zero := LawfulCommRing.mul_zero a
@[simp] theorem fzero_mul (a : Fp61) : Fp61.mul Fp61.zero a = Fp61.zero := LawfulCommRing.zero_mul a
@[simp] theorem fone_mul (a : Fp61) : Fp61.mul Fp61.one a = a := LawfulCommRing.one_mul a
@[simp] theorem fmul_one (a : Fp61) : Fp61.mul a Fp61.one = a := LawfulCommRing.mul_one a
theorem fadd_assoc (a b c : Fp61) : Fp61.add (Fp61.add a b) c = Fp61.add a (Fp61.add b c) :=
  LawfulCommRing.add_assoc a b c

/-- `Σ_{i < n} f i`. -/
def rsum : Nat → (Nat → Fp61) → Fp61
  | 0, _ => Fp61.zero
  | n + 1, f => Fp61.add (rsum n f) (f n)

theorem rsum_eq_zero : ∀ (n : Nat) (f : Nat → Fp61), (∀ i < n, f i = Fp61.zero) → rsum n f = Fp61.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [rsum, rsum_eq_zero n f (fun i hi => h i (by omega)), h n (by omega), fadd_zero]

theorem rsum_single : ∀ (n : Nat) (f : Nat → Fp61) (k : Nat), k < n →
    (∀ i < n, i ≠ k → f i = Fp61.zero) → rsum n f = f k
  | 0, _, _, hk, _ => absurd hk (by omega)
  | n + 1, f, k, hk, h => by
    simp only [rsum]
    by_cases hkn : k = n
    · subst hkn
      rw [rsum_eq_zero k f (fun i hi => h i (by omega) (by omega)), fzero_add]
    · rw [rsum_single n f k (by omega) (fun i hi hik => h i (by omega) hik), h n (by omega) (Ne.symm hkn),
        fadd_zero]

theorem rsum_congr : ∀ (n : Nat) (f g : Nat → Fp61), (∀ i < n, f i = g i) → rsum n f = rsum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [rsum, rsum_congr n f g (fun i hi => h i (by omega)), h n (by omega)]

@[simp] theorem portVal_nil (ins : List Fp61) (k : Nat) : portVal [] ins k = Fp61.zero := rfl

theorem portVal_cons (pt : Nat × QTerm) (l : List (Nat × QTerm)) (ins : List Fp61) (k : Nat) :
    portVal (pt :: l) ins k = if pt.1 = k then Fp61.add (pt.2.val ins) (portVal l ins k) else portVal l ins k :=
  rfl

theorem portVal_append : ∀ (l₁ l₂ : List (Nat × QTerm)) (ins : List Fp61) (k : Nat),
    portVal (l₁ ++ l₂) ins k = Fp61.add (portVal l₁ ins k) (portVal l₂ ins k)
  | [], l₂, ins, k => by simp
  | pt :: l₁, l₂, ins, k => by
    rw [List.cons_append, portVal_cons, portVal_cons, portVal_append l₁ l₂ ins k]
    split
    · rw [fadd_assoc]
    · rfl

theorem portVal_flatMap_range : ∀ (n : Nat) (f : Nat → List (Nat × QTerm)) (ins : List Fp61) (k : Nat),
    portVal ((List.range n).flatMap f) ins k = rsum n fun i => portVal (f i) ins k
  | 0, _, _, _ => rfl
  | n + 1, f, ins, k => by
    rw [List.range_succ, List.flatMap_append, portVal_append, portVal_flatMap_range n f ins k]
    simp [rsum]

theorem portVal_map_range (n : Nat) (f : Nat → Nat × QTerm) (ins : List Fp61) (k : Nat) :
    portVal ((List.range n).map f) ins k = rsum n fun i => portVal [f i] ins k := by
  rw [← portVal_flatMap_range]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.flatMap_append, ih]; simp

theorem portVal_of_ports_ne : ∀ (l : List (Nat × QTerm)) (ins : List Fp61) (k : Nat),
    (∀ pt ∈ l, pt.1 ≠ k) → portVal l ins k = Fp61.zero
  | [], _, _, _ => rfl
  | pt :: l, ins, k, h => by
    rw [portVal_cons, ite_of_neg (h pt (List.mem_cons_self ..)),
      portVal_of_ports_ne l ins k (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem portVal_single (p : Nat) (t : QTerm) (ins : List Fp61) (k : Nat) :
    portVal [(p, t)] ins k = if p = k then t.val ins else Fp61.zero := by
  rw [portVal_cons]; split <;> simp

/-- Row-major indices are injective on `j < d`. -/
theorem idx_inj {d i j i' j' : Nat} (hj : j < d) (hj' : j' < d) (h : i * d + j = i' * d + j') :
    i = i' ∧ j = j' := by
  have hd : 0 < d := by omega
  have h1 : (i * d + j) / d = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (i' * d + j') / d = i' := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hj', Nat.add_zero]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

theorem idx_lt {d i j r : Nat} (hi : i < r) (hj : j < d) : i * d + j < r * d := by
  have : (i + 1) * d ≤ r * d := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at this
  omega

/-! ## Closed forms -/

theorem portVal_const (c : Fp61) (pl ins : List Fp61) : portVal ((Op.const c).terms pl) ins 0 = c := by
  simp [Op.terms, portVal_cons, QTerm.val]

theorem portVal_add (pl ins : List Fp61) :
    portVal (Op.add.terms pl) ins 0 = Fp61.add (ins.getD 0 Fp61.zero) (ins.getD 1 Fp61.zero) := by
  simp [Op.terms, portVal_cons, QTerm.val]

theorem portVal_scale (c : Fp61) (pl ins : List Fp61) :
    portVal ((Op.scale c).terms pl) ins 0 = Fp61.mul c (ins.getD 0 Fp61.zero) := by
  simp [Op.terms, portVal_cons, QTerm.val]

theorem portVal_mul (pl ins : List Fp61) :
    portVal (Op.mul.terms pl) ins 0 = Fp61.mul (ins.getD 0 Fp61.zero) (ins.getD 1 Fp61.zero) := by
  simp [Op.terms, portVal_cons, QTerm.val]

theorem portVal_matVec (r c o : Nat) (pl ins : List Fp61) {i : Nat} (hi : i < r) :
    portVal ((Op.matVec r c o).terms pl) ins i =
      rsum c fun j => Fp61.mul (pl.getD (i * c + j) Fp61.zero) (ins.getD j Fp61.zero) := by
  simp only [Op.terms]
  rw [portVal_flatMap_range, rsum_single r _ i hi]
  · rw [portVal_flatMap_range]
    apply rsum_congr
    intro j _
    split
    · rename_i hz; rw [hz]; simp
    · rw [portVal_single]; simp [QTerm.val]
  · intro i' _ hne
    rw [portVal_flatMap_range]
    apply rsum_eq_zero
    intro j _
    split
    · rfl
    · rw [portVal_single, ite_of_neg hne]

theorem portVal_varMatVec (r c : Nat) (pl ins : List Fp61) {i : Nat} (hi : i < r) :
    portVal ((Op.varMatVec r c false).terms pl) ins i =
      rsum c fun j => Fp61.mul (ins.getD (i * c + j) Fp61.zero) (ins.getD (r * c + j) Fp61.zero) := by
  simp only [Op.terms, Bool.false_eq_true, ite_false]
  rw [portVal_flatMap_range, rsum_single r _ i hi]
  · rw [portVal_map_range]
    apply rsum_congr
    intro j _
    rw [portVal_single]; simp [QTerm.val]
  · intro i' _ hne
    rw [portVal_map_range]
    apply rsum_eq_zero
    intro j _
    rw [portVal_single, ite_of_neg hne]

theorem portVal_varMatVec_t (r c : Nat) (pl ins : List Fp61) {j : Nat} (hj : j < c) :
    portVal ((Op.varMatVec r c true).terms pl) ins j =
      rsum r fun i => Fp61.mul (ins.getD (i * c + j) Fp61.zero) (ins.getD (r * c + i) Fp61.zero) := by
  simp only [Op.terms, ite_true]
  rw [portVal_flatMap_range]
  apply rsum_congr
  intro i _
  rw [portVal_map_range, rsum_single c _ j hj]
  · rw [portVal_single]; simp [QTerm.val]
  · intro j' _ hne
    rw [portVal_single, ite_of_neg hne]

theorem portVal_outer (r c : Nat) (pl ins : List Fp61) {i j : Nat} (hi : i < r) (hj : j < c) :
    portVal ((Op.outer r c).terms pl) ins (i * c + j) =
      Fp61.mul (ins.getD i Fp61.zero) (ins.getD (r + j) Fp61.zero) := by
  simp only [Op.terms]
  rw [portVal_flatMap_range, rsum_single r _ i hi]
  · rw [portVal_map_range, rsum_single c _ j hj]
    · rw [portVal_single]; simp [QTerm.val]
    · intro j' hj' hne
      rw [portVal_single, ite_of_neg (fun h => hne (idx_inj hj' hj h).2)]
  · intro i' _ hne
    rw [portVal_map_range]
    apply rsum_eq_zero
    intro j' hj'
    rw [portVal_single, ite_of_neg (fun h => hne (idx_inj hj' hj h).1)]

theorem portVal_rankOneUpdate (d : Nat) (alpha : Fp61) (pl ins : List Fp61) {i j : Nat}
    (hi : i < d) (hj : j < d) :
    portVal ((Op.rankOneUpdate d alpha).terms pl) ins (i * d + j) =
      Fp61.add (Fp61.mul alpha (ins.getD (i * d + j) Fp61.zero))
        (Fp61.mul (ins.getD (d * d + i) Fp61.zero) (ins.getD (d * d + d + j) Fp61.zero)) := by
  simp only [Op.terms]
  rw [portVal_flatMap_range, rsum_single d _ i hi]
  · rw [portVal_flatMap_range, rsum_single d _ j hj]
    · rw [portVal_append]
      split
      · rename_i ha; subst ha; simp [portVal_single, QTerm.val]
      · simp [portVal_single, QTerm.val]
    · intro j' hj' hne
      apply portVal_of_ports_ne
      intro pt hpt
      have hp : pt.1 = i * d + j' := by
        split at hpt <;> simp at hpt <;> (try rcases hpt with rfl | rfl) <;> (try subst hpt) <;> rfl
      rw [hp]; exact fun h => hne (idx_inj hj' hj h).2
  · intro i' _ hne
    rw [portVal_flatMap_range]
    apply rsum_eq_zero
    intro j' hj'
    apply portVal_of_ports_ne
    intro pt hpt
    have hp : pt.1 = i' * d + j' := by
      split at hpt <;> simp at hpt <;> (try rcases hpt with rfl | rfl) <;> (try subst hpt) <;> rfl
    rw [hp]; exact fun h => hne (idx_inj hj' hj h).1

end Dsig.Hypergraph
