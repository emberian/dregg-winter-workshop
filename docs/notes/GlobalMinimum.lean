/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/GlobalMinimum.lean

The defect is the least upper bound on excess squared distance over all
comparison inputs, when the bound exists. The integer proof needs only
the upper inequalities. Convexity of the real formulation, the construction
of a cheap certificate for general operators and wire binding are separate.
-/
namespace GlobalMinimum
set_option autoImplicit false

structure Geometry (X : Type) where
  dist2 : X → X → Int
  nonneg : ∀ x y, 0 ≤ dist2 x y
  zero : ∀ x y, dist2 x y = 0 ↔ x = y

variable {X : Type} (g : Geometry X)

structure Layer (g : Geometry X) where
  f : X → X
  scale : Int
  positive : 0 < scale
  lip : ∀ x a, g.dist2 (f x) (f a) ≤ scale * g.dist2 x a

def Upper (t : Layer g) (x y : X) (d : Int) :=
  ∀ a, g.dist2 y (t.f a) ≤ d + t.scale * g.dist2 x a

theorem local_exact (t : Layer g) (x y : X) :
    Upper g t x y 0 ↔ y = t.f x := by
  constructor
  · intro h
    have hx := h x
    rw [(g.zero x x).mpr rfl] at hx
    apply (g.zero _ _).mp
    have := g.nonneg y (t.f x)
    simp at hx; omega
  · rintro rfl a
    exact Int.zero_add _ ▸ t.lip x a

def eval : List (Layer g) → X → X
  | [], x => x
  | t :: ts, x => eval ts (t.f x)

def gain : List (Layer g) → Int
  | [] => 1
  | t :: ts => gain ts * t.scale

theorem gain_pos (ts : List (Layer g)) : 0 < gain g ts := by
  induction ts with
  | nil => exact Int.zero_lt_one
  | cons t _ ih => exact Int.mul_pos ih t.positive

-- A label is (proposed output, proposed local upper bound). Each next
-- input is the previous output. A wire that can be silently reset does
-- not have this type.
inductive Trace : List (Layer g) → X → X → List (X × Int) → Int → Prop
  | done (x) : Trace [] x x [] 0
  | more {t ts x y z ds d D} (first : Upper g t x y d)
      (rest : Trace ts y z ds D) :
      Trace (t :: ts) x z ((y,d) :: ds) (D + gain g ts * d)

def canonical : List (Layer g) → X → List (X × Int)
  | [], _ => []
  | t :: ts, x => (t.f x,0) :: canonical ts (t.f x)

theorem exists_zero (ts : List (Layer g)) (x : X) :
    Trace g ts x (eval g ts x) (canonical g ts x) 0 := by
  induction ts generalizing x with
  | nil => exact .done x
  | cons t ts ih =>
    have h := Trace.more (g := g) ((local_exact g t x _).mpr rfl) (ih (t.f x))
    simpa only [eval, canonical, Int.mul_zero, Int.add_zero] using h

theorem tube {ts : List (Layer g)} {x z ds D} (h : Trace g ts x z ds D) (a : X) :
    g.dist2 z (eval g ts a) ≤ D + gain g ts * g.dist2 x a := by
  induction h generalizing a with
  | done => simp [eval, gain]
  | @more t ts x y z ds d D first _ ih =>
    have wrapped := Int.mul_le_mul_of_nonneg_left (first a) (Int.le_of_lt (gain_pos g ts))
    specialize ih (t.f a)
    rw [Int.mul_add, ← Int.mul_assoc] at wrapped
    simp only [eval, gain]
    omega

theorem minimum {ts : List (Layer g)} {x z ds D} (h : Trace g ts x z ds D) :
    g.dist2 z (eval g ts x) ≤ D ∧ 0 ≤ D ∧
      (D = 0 ↔ ds = canonical g ts x) := by
  have le := tube g h x
  rw [(g.zero x x).mpr rfl, Int.mul_zero, Int.add_zero] at le
  refine ⟨le, Int.le_trans (g.nonneg ..) le, ?_⟩
  clear le
  induction h with
  | done => simp [canonical]
  | @more t ts x y z ds d D first rest ih =>
    have dx := first x
    rw [(g.zero x x).mpr rfl, Int.mul_zero, Int.add_zero] at dx
    have dn := Int.le_trans (g.nonneg ..) dx
    have rem := tube g rest y
    rw [(g.zero y y).mpr rfl, Int.mul_zero, Int.add_zero] at rem
    have Dn := Int.le_trans (g.nonneg ..) rem
    have gn := gain_pos g ts
    constructor
    · intro sum
      have p : d = 0 := by
        by_cases pos : d > 0
        · have := Int.mul_pos gn pos; omega
        · omega
      subst d
      have := (local_exact g t x y).mp first
      subst y
      have zeroD : D = 0 := by simpa using sum
      simp [canonical, ih.mp zeroD]
    · intro e
      simp only [canonical, List.cons.injEq, Prod.mk.injEq] at e
      rcases e with ⟨⟨rfl,rfl⟩,r⟩
      simp [ih.mpr r]

-- For the one-sided aggregate tests, the defect is an energy difference.
-- This relation makes the equality of intermediate wires explicit.
inductive Budget (energy : X → Int) :
    List (Layer g) → X → X → List (X × Int) → Prop
  | done (x) : Budget energy [] x x []
  | more {t ts x y z ds}
      (localBound : Upper g t x y (energy y - t.scale * energy x))
      (tail : Budget energy ts y z ds) :
      Budget energy (t :: ts) x z ((y, energy y - t.scale * energy x) :: ds)

theorem telescope (energy : X → Int) {ts : List (Layer g)} {x z ds}
    (h : Budget g energy ts x z ds) :
    Trace g ts x z ds (energy z - gain g ts * energy x) := by
  induction h with
  | done => simpa [gain] using Trace.done (g := g) _
  | @more t ts x y z ds h _ ih =>
    have eq : energy z - gain g (t :: ts) * energy x =
        (energy z - gain g ts * energy y) + gain g ts * (energy y - t.scale * energy x) := by
      rw [gain]; grind
    rw [eq]
    exact .more h ih

theorem endpoint (energy : X → Int) {ts : List (Layer g)} {x z ds}
    (h : Budget g energy ts x z ds) :
    g.dist2 z (eval g ts x) ≤ energy z - gain g ts * energy x ∧
    (energy z = gain g ts * energy x ↔ ds = canonical g ts x) := by
  obtain ⟨le, _, eq⟩ := minimum g (telescope g energy h)
  exact ⟨le, by rw [← eq]; omega⟩

namespace Pair

abbrev Vec := Int × Int
def sq (v : Vec) := v.1*v.1 + v.2*v.2
def dot (v w : Vec) := v.1*w.1 + v.2*w.2
def dist (v w : Vec) := (v.1-w.1)*(v.1-w.1) + (v.2-w.2)*(v.2-w.2)
def sort (v : Vec) : Vec := (max v.1 v.2, min v.1 v.2)
def ok (v w : Vec) := w.1+w.2 = v.1+v.2 ∧ v.1 ≤ w.1 ∧ v.2 ≤ w.1

theorem honest (v : Vec) : sq (sort v) = sq v ∧ ok v (sort v) := by
  rcases Int.le_total v.1 v.2 with h|h
  · simp [ok, sort, sq, Int.max_eq_right h, Int.min_eq_left h]; omega
  · simp [ok, sort, sq, Int.max_eq_left h, Int.min_eq_right h]; omega

theorem inflation (v w : Vec) (h : ok v w) :
    sq w - sq v = 2*(w.1-v.1)*(w.1-v.2) := by
  have eq : w.2 = v.1+v.2-w.1 := by unfold ok at h; omega
  unfold sq
  rw [eq]; grind

theorem overlap (r v w : Vec) (h : ok v w) :
    dot v r ≤ dot w (sort r) := by
  have eq : w.2 = v.1+v.2-w.1 := by unfold ok at h; omega
  rcases Int.le_total r.1 r.2 with hr|hr
  · have p := Int.mul_nonneg (Int.sub_nonneg.mpr h.2.2) (Int.sub_nonneg.mpr hr)
    simp [dot, sort, Int.max_eq_right hr, Int.min_eq_left hr, eq]
    grind
  · have p := Int.mul_nonneg (Int.sub_nonneg.mpr h.2.1) (Int.sub_nonneg.mpr hr)
    simp [dot, sort, Int.max_eq_left hr, Int.min_eq_right hr, eq]
    grind

theorem expand (x y : Vec) : dist x y = sq x + sq y - 2 * dot x y := by
  unfold dist sq dot
  grind

theorem step (r v w : Vec) (h : ok v w) :
    dist w (sort r) ≤ sq w - sq v + dist v r := by
  rw [expand, expand, (honest r).1]
  have := overlap r v w h
  omega

private theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

def geometry : Geometry Vec where
  dist2 := dist
  nonneg x y := by unfold dist; exact Int.add_nonneg (square _) (square _)
  zero x y := by
    unfold dist
    have hx := square (x.1-y.1)
    have hy := square (x.2-y.2)
    constructor
    · intro h
      have h₁ := Int.mul_eq_zero.mp (show (x.1-y.1)*(x.1-y.1) = 0 by omega)
      have h₂ := Int.mul_eq_zero.mp (show (x.2-y.2)*(x.2-y.2) = 0 by omega)
      exact Prod.ext (by omega) (by omega)
    · rintro rfl; simp

def comparator : Layer geometry where
  f := sort
  scale := 1
  positive := by decide
  lip x y := by
    have h := step y x (sort x) (honest x).2
    simpa [geometry, (honest x).1] using h

theorem accepted (v w : Vec) (h : ok v w) :
    Upper geometry comparator v w (sq w - comparator.scale * sq v) := by
  intro a
  simpa [comparator, geometry] using step a v w h

-- Coordinates doubled to express a half-unit outward step with integers.
-- If the pre-round candidates satisfy the two comparator inequalities,
-- subtract precisely the energy attributable to the disclosed rounding.
theorem rounding (h l t : Int) :
    sq (2*h,2*l) - sq (2*h-t,2*l+t) = 4*t*(h-l)-2*t*t := by
  unfold sq
  grind

end Pair
end GlobalMinimum
