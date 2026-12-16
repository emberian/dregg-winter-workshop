import GlobalMinimum

/-!
From docs/notes run

    d=$(mktemp -d)
    lean +v4.37.0-rc2 -j2 -o "$d/GlobalMinimum.olean" GlobalMinimum.lean
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 ProximalBudget.lean

Integer Fenchel–Young certificates for the squared-distance objective in
GlobalMinimum. We only need weak duality on the two effective domains and
equality at the reference split. This avoids any assumption that a grid is
closed under arbitrary real proximal maps. Existence of an exact split is
a separate hypothesis when building a total layer.
-/

namespace ProximalBudget
open GlobalMinimum
set_option autoImplicit false

variable {X : Type}

/-- Polarization for sums and differences, plus translation invariance on
    equal sums. The two-coordinate instance below proves all three laws. -/
structure Space (X : Type) where
  g : Geometry X
  add : X → X → X
  sub : X → X → X
  dot : X → X → Int
  sum : ∀ p u q v, g.dist2 (add p u) (add q v) =
    g.dist2 p q + g.dist2 u v + 2 * (dot p u - dot q u - dot p v + dot q v)
  diff : ∀ p u q v, g.dist2 (sub p u) (sub q v) =
    g.dist2 p q + g.dist2 u v - 2 * (dot p u - dot q u - dot p v + dot q v)
  fiber : ∀ p u q v, add p u = add q v → g.dist2 p q = g.dist2 u v

variable {S : Space X}

structure Dual (S : Space X) where
  primal : X → Prop
  dual : X → Prop
  ψ : X → Int
  conj : X → Int
  weak : ∀ p u, primal p → dual u → S.dot p u ≤ ψ p + conj u

structure Split (F : Dual S) where
  p : X
  u : X
  hp : F.primal p
  hu : F.dual u

variable {F : Dual S}

def Split.input (x : Split F) := S.add x.p x.u
def Split.reflected (x : Split F) := S.sub x.p x.u
def Split.gap (x : Split F) := F.ψ x.p + F.conj x.u - S.dot x.p x.u

theorem nonnegative (x : Split F) : 0 ≤ x.gap :=
  Int.sub_nonneg.mpr (F.weak _ _ x.hp x.hu)

/-- The two *crossed* weak duality inequalities pay for the cross term
    in both distance expansions. Even the comparison split can be inexact. -/
theorem cross (x a : Split F) :
    -(S.dot x.p x.u - S.dot a.p x.u - S.dot x.p a.u + S.dot a.p a.u)
      ≤ x.gap + a.gap := by
  have := F.weak _ _ a.hp x.hu
  have := F.weak _ _ x.hp a.hu
  unfold Split.gap
  omega

theorem proximal (x a : Split F) (ha : a.gap = 0) :
    S.g.dist2 x.p a.p + S.g.dist2 x.u a.u ≤
      S.g.dist2 x.input a.input + 2 * x.gap := by
  have := cross x a
  unfold Split.input
  rw [S.sum]
  omega

theorem reflected (x a : Split F) (ha : a.gap = 0) :
    S.g.dist2 x.reflected a.reflected ≤ S.g.dist2 x.input a.input + 4 * x.gap := by
  have := cross x a
  unfold Split.reflected Split.input
  rw [S.diff, S.sum]
  omega

/-- At the same input the primal and discarded errors coincide. -/
theorem same_input (x a : Split F) (ha : a.gap = 0) (eq : x.input = a.input) :
    S.g.dist2 x.p a.p ≤ x.gap ∧
    S.g.dist2 x.reflected a.reflected = 4 * S.g.dist2 x.p a.p := by
  have h := proximal x a ha
  have e := S.fiber _ _ _ _ eq
  have z : S.g.dist2 x.input a.input = 0 := (S.g.zero ..).mpr eq
  rw [z] at h
  unfold Split.input at z
  rw [S.sum] at z
  unfold Split.reflected
  rw [S.diff]
  omega

inductive Mode where
  | prox
  | reflect

def Mode.out (m : Mode) (x : Split F) : X := match m with
  | .prox => x.p
  | .reflect => x.reflected

def Mode.cost (m : Mode) (x : Split F) : Int := match m with
  | .prox => 2 * x.gap
  | .reflect => 4 * x.gap

theorem bound (m : Mode) (x a : Split F) (ha : a.gap = 0) :
    S.g.dist2 (m.out x) (m.out a) ≤ m.cost x + S.g.dist2 x.input a.input := by
  cases m <;> simp only [Mode.out, Mode.cost]
  · have := proximal x a ha
    have := S.g.nonneg x.u a.u
    omega
  · have := reflected x a ha
    omega

/-- The mixer can have bias and can lose information. All it supplies is
    the squared Lipschitz bound from GlobalMinimum.Layer. -/
structure Gate (F : Dual S) where
  mix : Layer S.g
  mode : Mode
  exactSplit : X → Split F
  wired : ∀ x, (exactSplit x).input = mix.f x
  tight : ∀ x, (exactSplit x).gap = 0

def Gate.layer (G : Gate F) : Layer S.g where
  f x := G.mode.out (G.exactSplit x)
  scale := G.mix.scale
  positive := G.mix.positive
  lip x a := by
    have h := bound G.mode (G.exactSplit x) (G.exactSplit a) (G.tight a)
    rw [G.wired, G.wired] at h
    have c : G.mode.cost (G.exactSplit x) = 0 := by
      cases G.mode <;> simp [Mode.cost, G.tight]
    rw [c, Int.zero_add] at h
    exact Int.le_trans h (G.mix.lip x a)

/-- Feed this result directly to Trace.more. The general minimum theorem
    then applies to mixed chains of proximal, reflected and other layers. -/
theorem accepted (G : Gate F) (x : X) (w : Split F) (wire : w.input = G.mix.f x) :
    Upper S.g G.layer x (G.mode.out w) (G.mode.cost w) := by
  intro a
  have h := bound G.mode w (G.exactSplit a) (G.tight a)
  rw [wire, G.wired] at h
  exact Int.le_trans h (Int.add_le_add_left (G.mix.lip x a) _)

namespace Plane
open GlobalMinimum.Pair

def plus (x y : Vec) : Vec := (x.1+y.1, x.2+y.2)
def minus (x y : Vec) : Vec := (x.1-y.1, x.2-y.2)

def plane : Space Vec where
  g := geometry
  add := plus
  sub := minus
  dot := dot
  sum p u q v := by simp only [geometry, plus, dist, dot]; grind
  diff p u q v := by simp only [geometry, minus, dist, dot]; grind
  fiber p u q v h := by
    simp only [plus, Prod.mk.injEq] at h
    have e₁ : p.1 - q.1 = -(u.1 - v.1) := by omega
    have e₂ : p.2 - q.2 = -(u.2 - v.2) := by omega
    simp [geometry, dist, e₁, e₂, Int.neg_mul_neg]

/-- Indicator of the descending cone and indicator of its polar. -/
def descending : Dual plane where
  primal p := p.2 ≤ p.1
  dual u := u.1 ≤ 0 ∧ u.1 + u.2 = 0
  ψ _ := 0
  conj _ := 0
  weak p u hp hu := by
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.sub_nonneg.mpr hp) hu.1
    have e : u.2 = -u.1 := by omega
    simp only [plane, dot, e]
    grind

/-- Double the input so odd pair sums also have an integral projection. -/
def lift (x y : Vec) (h : ok x y) : Split descending where
  p := plus x y
  u := minus x y
  hp := by simp only [descending, plus]; unfold ok at h; omega
  hu := by simp only [descending, minus]; unfold ok at h; omega

def twice (x : Vec) := plus x x

theorem lift_input (x y : Vec) (h : ok x y) : (lift x y h).input = twice x := by
  simp only [Split.input, plane, lift, twice, plus, minus, Prod.mk.injEq]
  omega

theorem lift_reflect (x y : Vec) (h : ok x y) :
    (lift x y h).reflected = twice y := by
  simp only [Split.reflected, plane, lift, twice, plus, minus, Prod.mk.injEq]
  omega

theorem lift_gap (x y : Vec) (h : ok x y) : (lift x y h).gap = sq y - sq x := by
  simp only [Split.gap, descending, plane, lift, plus, minus, sq, dot]
  grind

theorem twice_dist (x y : Vec) : plane.g.dist2 (twice x) (twice y) = 4 * dist x y := by
  simp only [plane, geometry, twice, plus, dist]
  grind

/-- Recover the comparator certificate from weak duality alone.
    The factor four for reflection cancels the coordinate scaling. -/
theorem sort_upper (x y : Vec) (h : ok x y) :
    Upper geometry comparator x y (sq y - sq x) := by
  intro a
  have tight : (lift a (sort a) (honest a).2).gap = 0 := by
    rw [lift_gap, (honest a).1, Int.sub_self]
  have t := reflected (lift x y h) _ tight
  rw [lift_input, lift_input, lift_reflect, lift_reflect, twice_dist, twice_dist, lift_gap] at t
  change dist y (sort a) ≤ sq y - sq x + 1 * dist x a
  omega

-- Projection averages the out-of-order pair (0, 2). Reflection swaps it.
example : ∃ w : Split descending, w.input = (0,2) ∧ w.gap = 0 ∧
    w.p = (1,1) ∧ w.reflected = (2,0) ∧ w.p ≠ sort w.input :=
  ⟨lift (0,1) (1,0) (by unfold ok; decide), by decide⟩

/-- Projection onto the nonnegative horizontal ray. -/
def ray : Dual plane where
  primal p := 0 ≤ p.1 ∧ p.2 = 0
  dual u := u.1 ≤ 0
  ψ _ := 0
  conj _ := 0
  weak p u hp hu := by
    simpa [plane, dot, hp.2] using Int.mul_nonpos_of_nonneg_of_nonpos hp.1 hu

def choose (p u : Int) (hp : 0 ≤ p) (hu : u ≤ 0) : Split ray :=
  ⟨(p,0), (u,0), ⟨hp,rfl⟩, hu⟩

def relu (z : Int) : Split ray :=
  choose (max 0 z) (min 0 z) (by omega) (by omega)

theorem relu_gap (z : Int) : (relu z).gap = 0 := by
  rcases Int.le_total 0 z with h|h
  · simp [Split.gap, ray, plane, relu, choose, dot, Int.min_eq_left h]
  · simp [Split.gap, ray, plane, relu, choose, dot, Int.max_eq_left h]

-- The one-input coefficients 1 and 4 are attained at the origin.
example : ∃ x : Split ray, x.input = (relu 0).input ∧ x.gap = 1 ∧
    plane.g.dist2 x.p (relu 0).p = 1 ∧
    plane.g.dist2 x.reflected (relu 0).reflected = 4 :=
  ⟨choose 1 (-1) (by decide) (by decide), by decide⟩

-- At different inputs even the primal alone requires coefficient at
-- least 2 in the limit. Excess squared error is 2n−1 for a gap of n.
theorem sharp (n : Int) (hn : 0 ≤ n) :
    let x := choose n (-1) hn (by decide)
    x.gap = n ∧
      plane.g.dist2 x.p (relu 0).p - plane.g.dist2 x.input (relu 0).input = 2*n-1 := by
  simp [Split.gap, Split.input, ray, plane, geometry, dist, dot, plus, relu, choose]
  grind

/-- Rank-one biased mixer. The second coordinate is lost. -/
def biased : Layer plane.g where
  f x := (x.1+1,0)
  scale := 1
  positive := by decide
  lip x a := by
    have h := Int.sq_nonneg (x.2-a.2)
    simp only [plane, geometry, dist]
    grind

def gate (m : Mode) : Gate ray where
  mix := biased
  mode := m
  exactSplit x := relu (x.1+1)
  wired x := by
    simp only [Split.input, plane, plus, relu, choose, biased, Prod.mk.injEq]
    omega
  tight _ := relu_gap _

-- Two biased gates in series. The candidate starts at (-1,7), projects
-- inexactly to (1,0), then reflects exactly at (2,0). Reference ends
-- at (1,0). The same proof composes with any further certified suffix.
theorem mixed : Trace plane.g [(gate .prox).layer, (gate .reflect).layer]
    (-1,7) (2,0) [((1,0),2), ((2,0),0)] 2 := by
  have a := accepted (gate .prox) (-1,7) (choose 1 (-1) (by decide) (by decide)) rfl
  have b := accepted (gate .reflect) (1,0) (relu 2) rfl
  exact .more a (.more b (.done (2,0)))

example : dist (2,0) (eval plane.g [(gate .prox).layer, (gate .reflect).layer] (-1,7)) ≤ 2 :=
  (minimum plane.g mixed).1

/-- Completing the square in b Δp + a Δu. -/
private theorem weighted (p u q v : Vec) (a b : Int) :
    0 ≤ b*b * dist p q + a*a * dist u v +
      2*a*b * (dot p u - dot q u - dot p v + dot q v) := by
  have h := Int.add_nonneg (Int.sq_nonneg (b*(p.1-q.1) + a*(u.1-v.1)))
                           (Int.sq_nonneg (b*(p.2-q.2) + a*(u.2-v.2)))
  unfold dist dot
  grind

/-- A strict contraction can absorb part of the proximal charge. If
    squared gain ≤ 1−(b/a)², the unit-gain budget is 2a/(a+b) times
    the gap. All arithmetic here is cross-multiplied. As b/a tends to 1 we approach
    the same-input coefficient. -/
theorem contraction {D : Dual plane} (x r : Split D) (hr : r.gap = 0)
    (a b E : Int) (hb : 0 ≤ b) (hba : b < a)
    (mix : a*a * dist x.input r.input ≤ (a*a-b*b) * E) :
    (a+b) * dist x.p r.p ≤ (a+b)*E + 2*a*x.gap := by
  have c := cross x r
  rw [hr, Int.add_zero] at c
  change -(dot x.p x.u - dot r.p x.u - dot x.p r.u + dot r.p r.u) ≤ x.gap at c
  have pos : 0 < a-b := by omega
  have coef := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (2:Int) by decide)
    (show 0 ≤ a by omega)) (Int.le_of_lt pos)
  have charge := Int.mul_le_mul_of_nonneg_left c coef
  have w := weighted x.p x.u r.p r.u a b
  have z := plane.sum x.p x.u r.p r.u
  change dist x.input r.input = dist x.p r.p + dist x.u r.u +
    2 * (dot x.p x.u - dot r.p x.u - dot x.p r.u + dot r.p r.u) at z
  rw [z] at mix
  apply Int.le_of_mul_le_mul_left _ pos
  grind

/-- Use spare gain in the layer's declared bound to charge a smaller
    integer upper bound. A real strict contraction on a discrete domain
    can be modeled on a coarser input grid, or the declared scale can
    exceed the actual squared gain. -/
theorem discounted {D : Dual plane} (G : Gate D) (m : G.mode = .prox)
    (x : Vec) (w : Split D) (wire : w.input = G.mix.f x)
    (a b d : Int) (hb : 0 ≤ b) (hba : b < a) (cost : 2*a*w.gap ≤ (a+b)*d)
    (mix : ∀ r, a*a * dist (G.mix.f x) (G.mix.f r) ≤
      (a*a-b*b) * (G.mix.scale * dist x r)) :
    Upper plane.g G.layer x w.p d := by
  intro r
  have gain := mix r
  rw [← wire, ← G.wired] at gain
  have h := contraction w (G.exactSplit r) (G.tight r) a b _ hb hba gain
  change dist w.p (G.mode.out (G.exactSplit r)) ≤ d + G.mix.scale * dist x r
  rw [m]
  apply Int.le_of_mul_le_mul_left _ (show 0 < a+b by omega)
  rw [Int.mul_add]
  exact Int.le_trans h (by omega)

end Plane
end ProximalBudget
