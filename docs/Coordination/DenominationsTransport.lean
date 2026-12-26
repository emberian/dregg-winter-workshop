import Coordination.DenominationsOffset
import Coordination.DenominationsRoutes

/-! For lists of D samples each, a coupling with denominator nD is a list of
pairs whose projections give n copies of the two lists, in any order.
Every rational coupling has this form after clearing denominators. -/
namespace Coordination.Denominations.Minimax

def gap (a b : Nat) := a - b + (b - a)

def cost (z : List (Nat × Nat)) := (z.map fun p => gap p.1 p.2).sum

def copies (n : Nat) (xs : List Nat) := (List.replicate n xs).flatten

def Coupling (xs ys : List Nat) (n : Nat) (z : List (Nat × Nat)) : Prop :=
  0 < n ∧ (z.map Prod.fst).Perm (copies n xs) ∧ (z.map Prod.snd).Perm (copies n ys)

def Within (xs ys : List Nat) (t : Nat) : Prop :=
  ∃ n z, Coupling xs ys n z ∧ cost z ≤ n * t

def OptimalCost (xs ys : List Nat) (t : Nat) : Prop :=
  (∃ z, Coupling xs ys 1 z ∧ cost z = t) ∧
  ∀ n z, Coupling xs ys n z → n * t ≤ cost z

private theorem copies_sum (n : Nat) (xs : List Nat) : (copies n xs).sum = n * xs.sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    unfold copies at *
    rw [List.replicate_succ, List.flatten_cons, List.sum_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem cost_bounds (z : List (Nat × Nat)) :
    (z.map Prod.fst).sum ≤ (z.map Prod.snd).sum + cost z ∧
    (z.map Prod.snd).sum ≤ (z.map Prod.fst).sum + cost z := by
  induction z with
  | nil => simp
  | cons p z ih =>
    simp only [cost, List.map_cons, List.sum_cons, gap] at *
    omega

theorem coupling_lower {xs ys : List Nat} {n : Nat} {z : List (Nat × Nat)}
    (h : Coupling xs ys n z) : n * gap xs.sum ys.sum ≤ cost z := by
  have e := cost_bounds z
  rw [h.2.1.sum_nat, h.2.2.sum_nat, copies_sum, copies_sum] at e
  rw [gap, Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  omega

theorem Within.mean {xs ys : List Nat} {t : Nat} (h : Within xs ys t) :
    xs.sum ≤ ys.sum + t := by
  obtain ⟨n,z,hz,le⟩ := h
  have h := Nat.le_of_mul_le_mul_left (Nat.le_trans (coupling_lower hz) le) hz.1
  unfold gap at h
  omega

variable {ds : List Nat} {r D w B d : Nat}

def TransportBudget (p : Law ds r D) (w : Nat) : Prop :=
  ∀ x y : List Nat, x.length = r → x.sum = ds.sum → y.length = r → y.sum = ds.sum →
    ∀ j : Nat, j < r → x[j]?.getD 0 = y[j]?.getD 0 →
      Within ((p.choices x).map (·.count j)) ((p.choices y).map (·.count j)) w

theorem TransportBudget.mean {p : Law ds r D} (h : TransportBudget p w) : Budget p w :=
  fun x y hx sx hy sy j hj eq => (h x y hx sx hy sy j hj eq).mean

/-- Marginal counts at amount u, indexed by rotated offsets. -/
def countGrid (D u a : Nat) := (List.range D).map fun v => u - (a + v) / D

theorem grid_total {u a : Nat} (hD : 0 < D) (ha : a ≤ D * u) :
    (countGrid D u a).sum + a = D * u := by
  have aux (vs : List Nat) (hv : ∀ v ∈ vs, v < D) :
      (vs.map fun v => u - (a + v) / D).sum +
      (vs.map fun v => (a + v) / D).sum = vs.length * u := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have h := Nat.div_le_div_right (c := D) (Nat.add_le_add_right ha v)
      rw [Nat.mul_add_div hD, Nat.div_eq_of_lt (hv v (by simp)), Nat.add_zero] at h
      specialize ih fun t ht => hv t (by simp [ht])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  simpa only [countGrid, grid_sum hD, List.length_range] using
    aux (List.range D) (fun _ => List.mem_range.mp)

private theorem ordered_cost (vs : List Nat) (f g : Nat → Nat)
    (h : (∀ v, f v ≤ g v) ∨ (∀ v, g v ≤ f v)) :
    cost (vs.map fun v => (f v,g v)) = gap (vs.map f).sum (vs.map g).sum := by
  have mono (a b : Nat → Nat) (le : ∀ v, a v ≤ b v) (l : List Nat) :
      (l.map a).sum ≤ (l.map b).sum := by
    induction l with
    | nil => simp
    | cons v l ih => exact Nat.add_le_add (le v) ih
  induction vs with
  | nil => simp [cost, gap]
  | cons v vs ih =>
    simp only [cost, List.map_cons, List.sum_cons, gap] at *
    rcases h with h|h <;> have := mono _ _ h vs <;> specialize h v <;> omega

/-- Align rotated offsets, which need not be the original joint draws. -/
theorem grid_optimal {xs ys : List Nat} {u a b : Nat} (hD : 0 < D)
    (ha : a ≤ D * u) (hb : b ≤ D * u)
    (hx : xs.Perm (countGrid D u a)) (hy : ys.Perm (countGrid D u b)) :
    OptimalCost xs ys (gap a b) ∧ gap xs.sum ys.sum = gap a b := by
  have ta := grid_total hD ha
  have tb := grid_total hD hb
  have hg : gap (countGrid D u a).sum (countGrid D u b).sum = gap a b := by unfold gap; omega
  have he : gap xs.sum ys.sum = gap a b := by rwa [hx.sum_nat, hy.sum_nat]
  refine ⟨⟨?_, fun n z hz => he ▸ coupling_lower hz⟩,he⟩
  let f := fun t v => u - (t+v)/D
  have mono (s t : Nat) (h : s ≤ t) (v : Nat) : f t v ≤ f s v :=
    Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.add_le_add_right h v)) _
  refine ⟨(List.range D).map (fun v => (f a v,f b v)), ⟨by decide,?_,?_⟩,
    (ordered_cost _ (f a) (f b) ?_).trans hg⟩
  · simpa [copies, List.map_map, Function.comp_def, countGrid, f] using hx.symm
  · simpa [copies, List.map_map, Function.comp_def, countGrid, f] using hy.symm
  · exact (Nat.le_total b a).imp (mono b a) (mono a b)

def GridLaw (p : Law ds r D) (f : List Nat → Nat → Nat) : Prop :=
  ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ j : Nat, j < r →
    f x j ≤ D * x[j]?.getD 0 ∧
    ((p.choices x).map (·.count j)).Perm (countGrid D (x[j]?.getD 0) (f x j))

variable {p : Law ds r D} {f : List Nat → Nat → Nat}

theorem GridLaw.distance (g : GridLaw p f) (hD : 0 < D) (x y : List Nat)
    (hx : x.length = r) (sx : x.sum = ds.sum) (hy : y.length = r) (sy : y.sum = ds.sum)
    (j : Nat) (hj : j < r) (eq : x[j]?.getD 0 = y[j]?.getD 0) :
    OptimalCost ((p.choices x).map (·.count j)) ((p.choices y).map (·.count j))
      (gap (f x j) (f y j)) ∧
    gap (Counts.count j (p.choices x)) (Counts.count j (p.choices y)) =
      gap (f x j) (f y j) := by
  have a := g x hx sx j hj
  have b := g y hy sy j hj
  rw [eq] at a
  exact grid_optimal hD a.1 b.1 a.2 b.2

theorem GridLaw.transport (g : GridLaw p f) (hD : 0 < D) (h : Budget p w) :
    TransportBudget p w := by
  intro x y hx sx hy sy j hj eq
  obtain ⟨⟨⟨z,hz,hc⟩,_⟩,e⟩ := g.distance hD x y hx sx hy sy j hj eq
  refine ⟨1,z,hz,?_⟩
  rw [hc, ← e, Nat.one_mul, gap]
  have := h x y hx sx hy sy j hj eq
  have := h y x hy sy hx sx j hj eq.symm
  omega

variable (t : Targets B r d D w) (hD : 0 < D) (hd : 2*d ≤ B)
include hD in
theorem sample_spec (x : List Nat) (hx : x.length = r) (sx : x.sum = B)
    (v : Nat) (hv : v < D) :
    let z := roundVec D v (t.fill x)
    Route (parts B d) x (assign x z) ∧
      ∀ j : Nat, j < x.length → (assign x z).count j = x[j]?.getD 0 - z[j]?.getD 0 :=
  assign_spec (by rw [roundVec_length, t.length x hx sx, hx])
    (roundVec_sum hD hv (t.total x hx sx)) sx
    (fun j hj => roundVec_cap hD j (t.cap x hx sx j (hx ▸ hj)))

/-- All offsets are equiprobable, even when they yield the same assignment. -/
def cyclic (t : Targets B r d D w) (hD : 0 < D) (hd : 2*d ≤ B) : Law (parts B d) r D where
  choices x := (List.range D).map fun v => assign x (roundVec D v (t.fill x))
  size _ _ _ := by simp
  valid x hx sx i hi := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact (sample_spec t hD x hx (sx.trans (parts_sum hd)) v (List.mem_range.mp hv)).1

theorem cyclic_grid : GridLaw (cyclic t hD hd) (fun x j => (t.fill x)[j]?.getD 0) := by
  intro x hx sx j hj
  rw [parts_sum hd] at sx
  refine ⟨Nat.le_trans (t.cap x hx sx j hj) (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  have perm := (roundVec_perm (ys := t.fill x) hD j (by rw [t.length x hx sx]; exact hj)).map
    (fun z => x[j]?.getD 0 - z)
  simp only [cyclic, List.map_map, Function.comp_def, countGrid] at perm ⊢
  refine List.Perm.trans (List.Perm.of_eq ?_) perm
  apply List.map_congr_left
  intro v hv
  exact (sample_spec t hD x hx sx v (List.mem_range.mp hv)).2 j (by omega)

theorem cyclic_mean (x : List Nat) (hx : x.length = r) (sx : x.sum = B)
    (j : Nat) (hj : j < r) :
    Counts.count j ((cyclic t hD hd).choices x) + (t.fill x)[j]?.getD 0 = D * x[j]?.getD 0 := by
  obtain ⟨cap,perm⟩ := cyclic_grid t hD hd x hx (sx.trans (parts_sum hd).symm) j hj
  unfold Counts.count
  rw [perm.sum_nat]
  exact grid_total hD cap

theorem cyclic_upper : TransportBudget (cyclic t hD hd) w := by
  apply (cyclic_grid t hD hd).transport hD
  intro x y hx sx hy sy j hj eq
  rw [parts_sum hd] at sx sy
  have a := cyclic_mean t hD hd x hx sx j hj
  have b := cyclic_mean t hD hd y hy sy j hj
  have c := t.width y x hy sy hx sx j hj eq.symm
  rw [eq] at a
  omega

end Coordination.Denominations.Minimax
