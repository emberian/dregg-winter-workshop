import Coordination.DenominationsLower
import Coordination.DenominationsTargets
import Coordination.DenominationsTen
import Coordination.DenominationsTransport

/-! # Minimax variation of a recipient's part count -/
namespace Coordination.Denominations.Minimax

/-- A common optimum w/D for both objectives. Every mean budget is at
least w/D. One law with exactly D tickets meets the transport budget,
which implies the same mean budget by TransportBudget.mean. -/
def Exact (B r d w D : Nat) : Prop :=
  0 < D ∧
  (∀ (ds : List Nat) (N δ : Nat) (p : Law ds r N),
    Counts.positive ds → ds.sum = B → ds.length + d = B → 0 < N →
    Budget p δ → N*w ≤ D*δ) ∧
  ∃ (ds : List Nat) (p : Law ds r D), Counts.positive ds ∧ ds.sum = B ∧
    ds.length + d = B ∧ TransportBudget p w

variable {B r d w D : Nat}

theorem from_targets (t : Targets B r d D w) (hD : 0 < D) (hd : 2*d ≤ B)
    (lower : ∀ (ds : List Nat) (N δ : Nat) (p : Law ds r N),
      Counts.positive ds → ds.sum = B → ds.length + d = B → 0 < N →
      Budget p δ → N*w ≤ D*δ) : Exact B r d w D :=
  ⟨hD,lower,parts B d,cyclic t hD hd,parts_positive B d,parts_sum hd,
    by rw [parts_length hd]; omega,cyclic_upper t hD hd⟩

theorem exact_divisible (hr : 3 ≤ r) (hB : r < B) (hd : 2*d ≤ B-r)
    (div : r-2 ∣ B-2) : Exact B r d (d*(r-2)) (2*(B-r)) := by
  apply from_targets (linearTargets hr hB hd) (by omega) (by omega)
  intro ds N δ p pos s len _ h
  have e := lower_divisible p pos hr (by omega) h (by rwa [s])
  rwa [s, show B-ds.length = d by omega, Nat.mul_assoc N] at e

theorem exact_even (hr : 3 ≤ r) (hB : r < B) (he : r % 2 = 0)
    (hd : 2*d ≤ B-r+1) (div : r-2 ∣ B-r+1) :
    Exact B r d (d*(r-2)) (2*(B-r+1)) := by
  have ev : 2 ∣ B-r+1 := Nat.dvd_trans (by omega : 2 ∣ r-2) div
  apply from_targets (parityTargets hr hB he (by omega) hd) (by omega) (by omega)
  intro ds N δ p pos s len _ h
  have e := lower_succ p pos hr (by omega) h (by rwa [s])
  rwa [s, show B-ds.length = d by omega, Nat.mul_assoc N] at e

theorem four_recipients (hB : 5 ≤ B) (ho : B % 2 = 1) (hd : 2*d ≤ B-3) :
    Exact B 4 d (2*d) (2*(B-3)) := by
  rw [Nat.mul_comm 2 d, show B-3 = B-4+1 by omega]
  exact exact_even (by decide) (by omega) rfl (by omega) (by omega)

theorem exact_nine (hd : d ≤ 2) : Exact 9 5 d (4*d) 14 := by
  apply from_targets (nineTargets hd) (by decide) (by omega)
  intro ds N δ p pos s len _ h
  have e := lower_nine p pos s h
  rw [show ds.sum-ds.length = d by omega] at e
  rw [Nat.mul_left_comm]
  omega

theorem ten_transport : TransportBudget tenLaw 2 := by
  have grid : GridLaw tenLaw tenMean :=
    fun x hx sx j hj => ⟨ten_cap x hx sx j hj, ten_marginal x hx sx j hj⟩
  exact grid.transport (by decide) ten_upper

theorem exact_ten : Exact 10 3 4 2 7 := by
  refine ⟨by decide,?_,_,tenLaw,?_,rfl,rfl,ten_transport⟩
  · intro ds N δ p pos s len _ h
    have e := lower_divisible p pos (by decide) (by omega) h (by simp)
    rw [s, show 10-ds.length = 4 by omega] at e
    omega
  · intro a ha
    simp at ha
    omega

theorem separation :
    Exact 10 3 4 2 7 ∧ TransportBudget tenLaw 2 ∧
    (∀ (N δ : Nat) (p : Law [2,2,2,2,1,1] 3 N), Budget p δ → N ≤ 2*δ) ∧
    2*2 < 7*1 :=
  ⟨exact_ten,ten_transport,fun _ _ => twos_lower,by decide⟩

/-- At four units the simple linear construction exceeds capacity.
Give the two to an eligible recipient, tossing a fair coin if both qualify. -/
private def fourTargets : Targets 4 3 1 2 1 := by
  let g := fun v : Nat => if v < 2 then 0 else 2
  refine clippedTargets (k := 1) g 0 ?_ ?_
  · intro v
    unfold endpoint clip g
    split <;> omega
  · intro x len bal
    rcases x with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,t⟩⟩⟩⟩ <;> simp at len
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, endpoint, clip, g] at *
    split <;> split <;> split <;> omega

theorem four_units : Exact 4 3 1 1 2 := by
  apply from_targets fourTargets (by decide) (by decide)
  intro ds N δ p pos s len _ h
  have e := lower_divisible p pos (by decide) (by omega) h (by simp)
  rw [s, show 4-ds.length = 1 by omega] at e
  omega


theorem linear_upper (hr : 3 ≤ r) (hB : r < B) (hd : 2*d ≤ B-r) :
    TransportBudget (cyclic (linearTargets hr hB hd) (by omega) (by omega)) (d*(r-2)) :=
  cyclic_upper _ _ _

theorem parity_upper (hr : 3 ≤ r) (hB : r < B) (he : r % 2 = 0) (ho : B % 2 = 1)
    (hd : 2*d ≤ B-r+1) :
    TransportBudget (cyclic (parityTargets hr hB he ho hd) (by omega) (by omega)) (d*(r-2)) :=
  cyclic_upper _ _ _

/-- Restrict to the first three recipients for necessity. Unit parts
give deterministic counts on the entire demand space. -/
theorem zero_iff {ds : List Nat} {N : Nat} (p : Law ds r N) (pos : Counts.positive ds)
    (hr : 3 ≤ r) (hn : 0 < N) : Budget p 0 ↔ ∀ a ∈ ds, a = 1 := by
  have len (a b c : Nat) : (Counts.request (r-3) a b c).length = r := by
    simp [Counts.request]; omega
  have bal (a b c : Nat) (h : a+b+c = ds.sum) :
      (Counts.request (r-3) a b c).sum = ds.sum := by
    simp [Counts.request, List.sum_replicate_nat]; omega
  constructor
  · intro h
    let q : Counts.Law ds (r-3) N :=
      ⟨fun a b c => p.choices (Counts.request (r-3) a b c),
       fun a b c e => p.size _ (len a b c) (bal a b c e),
       fun a b c e => p.valid _ (len a b c) (bal a b c e)⟩
    apply (Counts.exact_privacy q hn pos).mp
    intro a b c x y z s t
    have e := h _ _ (len a b c) (bal a b c s) (len x y z) (bal x y z t)
    exact ⟨fun u => e 0 (by omega) u, fun u => e 2 (by omega) u⟩
  · intro ones
    have amount (j : Nat) (aa ii : List Nat) (unit : ∀ a ∈ aa, a = 1)
        (len : ii.length = aa.length) : Counts.amount j aa ii = ii.count j := by
      induction aa generalizing ii with
      | nil => simp at len; simp [len, Counts.amount]
      | cons a aa ih =>
        cases ii with
        | nil => simp at len
        | cons i ii =>
          have e := ih ii (fun b hb => unit b (by simp [hb])) (by simpa using len)
          simp only [Counts.amount, List.count_cons, unit a (by simp), e, beq_iff_eq, Nat.add_comm]
    have total (x : List Nat) (hx : x.length = r) (sx : x.sum = ds.sum) (j : Nat) :
        Counts.count j (p.choices x) = N * x[j]?.getD 0 := by
      have e : ((p.choices x).map (·.count j)) =
          (p.choices x).map (fun _ => x[j]?.getD 0) := by
        apply List.map_congr_left
        intro i hi
        have path := p.valid x hx sx i hi
        exact (amount j ds i ones path.conservation.2).symm.trans (Counts.amount_eq j path)
      simp [Counts.count, e, List.map_const', List.sum_replicate_nat, p.size x hx sx]
    intro x y hx sx hy sy j _ eq
    rw [total x hx sx j, total y hy sy j, eq, Nat.add_zero]
    exact Nat.le_refl _

end Coordination.Denominations.Minimax
