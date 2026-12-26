import Coordination.DenominationsSymmetry

/-! # Finite enumerations

Up to order, the demand vectors with sum `B` and the multisets of `m` positive parts are the
partitions listed by `splits`. -/
namespace Coordination.Denominations.Minimax
open OrderedField

/-- `f n`, with `n` evaluated first when the kernel runs the checks. -/
def force {α : Type u} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] theorem force_eq {α : Type u} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

/-! ## All multisets of positive numbers with a given sum -/

/-- The multisets of at most `m` numbers from one to `k` with sum `s`, each as one list. -/
def splits : Nat → Nat → Nat → List (List Nat)
  | 0, _, s => if Nat.beq s 0 then [[]] else []
  | k+1, m, s => if Nat.ble s ((k+1)*m) then
      (List.range (min m (s/(k+1)) + 1)).flatMap fun n =>
        (splits k (m-n) (s - n*(k+1))).map (List.replicate n (k+1) ++ ·)
    else []

private theorem sum_le_mul {k : Nat} {l : List Nat} (h : ∀ a ∈ l, a ≤ k) : l.sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem splits_complete (k m : Nat) (ds : List Nat) (pos : ∀ a ∈ ds, 0 < a ∧ a ≤ k)
    (hm : ds.length ≤ m) : ∃ e ∈ splits k m ds.sum, ds.Perm e := by
  induction k generalizing ds m with
  | zero =>
    have : ds = [] := by
      cases ds with
      | nil => rfl
      | cons a _ => have := pos a (by simp); omega
    subst this
    exact ⟨[],by simp [splits],.refl _⟩
  | succ k ih =>
    have perm := List.filter_append_perm (· == k+1) ds
    rw [List.filter_beq] at perm
    generalize hu : ds.filter (fun a => !(a == k+1)) = u at perm
    have mu : ∀ a ∈ u, 0 < a ∧ a ≤ k := by
      intro a ha
      rw [← hu, List.mem_filter] at ha
      have := pos a ha.1
      have : a ≠ k+1 := by simpa using ha.2
      omega
    have total := perm.sum_nat
    have len := perm.length_eq
    rw [List.sum_append, List.sum_replicate_nat] at total
    rw [List.length_append, List.length_replicate] at len
    obtain ⟨e,he,pe⟩ := ih (m - ds.count (k+1)) u mu (by omega)
    have small : ds.count (k+1) ≤ ds.sum / (k+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
        (show ds.count (k+1) * (k+1) ≤ ds.sum by omega)
    have bound : ds.sum ≤ (k+1)*m :=
      Nat.le_trans (sum_le_mul fun a ha => (pos a ha).2) (Nat.mul_le_mul_left _ hm)
    refine ⟨List.replicate (ds.count (k+1)) (k+1) ++ e, ?_, perm.symm.trans (pe.append_left _)⟩
    rw [splits, ite_eq_left (Nat.ble_eq.mpr bound), List.mem_flatMap]
    refine ⟨ds.count (k+1), List.mem_range.mpr (by omega), ?_⟩
    rw [show ds.sum - ds.count (k+1) * (k+1) = u.sum by omega]
    exact List.mem_map.mpr ⟨e,he,rfl⟩

theorem le_sum {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Every demand vector up to order, as positive amounts and then zeros. -/
def demands (r B : Nat) : List (List Nat) :=
  (splits B r B).map fun e => e ++ List.replicate (r - e.length) 0

theorem demands_complete {r B : Nat} {x : List Nat} (hx : x.length = r) (sx : x.sum = B) :
    ∃ s ∈ demands r B, x.Perm s := by
  have perm := List.filter_append_perm (· == 0) x
  rw [List.filter_beq] at perm
  generalize hu : x.filter (fun a => !(a == 0)) = u at perm
  have total := perm.sum_nat
  have len := perm.length_eq
  rw [List.sum_append, List.sum_replicate_nat] at total
  rw [List.length_append, List.length_replicate] at len
  have us : u.sum = B := by omega
  obtain ⟨e,he,pe⟩ := splits_complete B r u (fun a ha => by
    refine ⟨?_, us ▸ le_sum ha⟩
    rw [← hu, List.mem_filter] at ha
    have : a ≠ 0 := by simpa using ha.2
    omega) (by omega)
  rw [us] at he
  have le := pe.length_eq
  refine ⟨e ++ List.replicate (r - e.length) 0, List.mem_map.mpr ⟨e,he,rfl⟩, ?_⟩
  rw [show r - e.length = x.count 0 by omega]
  exact perm.symm.trans ((pe.append_left _).trans List.perm_append_comm)

/-- The parts larger than one, each given by its excess over one. -/
def bigs (e : List Nat) : List Nat := e.map (· + 1)

/-- `m` parts: those of `bigs e`, then units. -/
def shape (e : List Nat) (m : Nat) : List Nat := bigs e ++ List.replicate (m - e.length) 1

theorem shape_complete {ds : List Nat} {d : Nat} (pos : Counts.positive ds)
    (hd : ds.length + d = ds.sum) :
    ∃ e ∈ splits d ds.length d, e.length ≤ ds.length ∧ ds.Perm (shape e ds.length) := by
  have perm := List.filter_append_perm (· == 1) ds
  rw [List.filter_beq] at perm
  generalize hu : ds.filter (fun a => !(a == 1)) = u at perm
  have mu : ∀ a ∈ u, 2 ≤ a := by
    intro a ha
    rw [← hu, List.mem_filter] at ha
    have := pos a ha.1
    have : a ≠ 1 := by simpa using ha.2
    omega
  have total := perm.sum_nat
  have len := perm.length_eq
  rw [List.sum_append, List.sum_replicate_nat] at total
  rw [List.length_append, List.length_replicate] at len
  have ex : (u.map (· - 1)).sum + u.length = u.sum ∧ (u.map (· - 1)).map (· + 1) = u := by
    clear hu perm total len
    induction u with
    | nil => simp
    | cons a u ih =>
      have := mu a (by simp)
      obtain ⟨h₁,h₂⟩ := ih fun b hb => mu b (by simp [hb])
      simp only [List.map_cons, List.sum_cons, List.length_cons, h₂]
      exact ⟨by omega,by rw [Nat.sub_add_cancel (by omega)]⟩
  have us : (u.map (· - 1)).sum = d := by omega
  obtain ⟨e,he,pe⟩ := splits_complete d ds.length (u.map (· - 1)) (fun a ha => by
    refine ⟨?_, us ▸ le_sum ha⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have := mu b hb
    omega) (by rw [List.length_map]; omega)
  rw [us] at he
  have le := pe.length_eq
  rw [List.length_map] at le
  refine ⟨e,he,by omega,?_⟩
  unfold shape bigs
  rw [show ds.length - e.length = ds.count 1 by omega]
  refine perm.symm.trans (List.perm_append_comm.trans (List.Perm.append_right _ ?_))
  have := pe.map (· + 1)
  rwa [ex.2] at this

theorem shape_spec {e : List Nat} {m : Nat} (h : e.length ≤ m) :
    Counts.positive (shape e m) ∧ (shape e m).sum = e.sum + m ∧ (shape e m).length = m := by
  have s : (bigs e).sum = e.sum + e.length := by
    clear h
    unfold bigs
    induction e with
    | nil => simp
    | cons a e ih => simp [ih]; omega
  refine ⟨?_,?_,?_⟩
  · intro a ha
    simp only [shape, bigs, List.mem_append, List.mem_map, List.mem_replicate] at ha
    omega
  · simp [shape, s, List.sum_replicate_nat]; omega
  · simp [shape, bigs]; omega

/-- `check` holds along two lists of the same length. -/
def along {α : Type v} {β : Type w} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => check a b && along check as bs
  | _, _ => false

theorem along_mem {α : Type v} {β : Type w} {check : α → β → Bool} {as : List α} {bs : List β}
    (h : along check as bs = true) {a : α} (ha : a ∈ as) : ∃ b, check a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons c as ih =>
    cases bs with
    | nil => simp [along] at h
    | cons b bs =>
      rw [along, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨b,h.1⟩
      · exact ih h.2 ha

end Coordination.Denominations.Minimax
