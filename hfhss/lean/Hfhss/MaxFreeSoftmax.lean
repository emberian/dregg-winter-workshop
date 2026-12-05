import Hfhss.DarkPouw

/-!
# Max-free softmax: the score bound that keeps the exp table's input in its domain

`crates/dark-pouw/src/bin/dark_attention_3proc.rs`. The dark softmax subtracts a public constant `C` from each
integer score `z` (no row maximum) and evaluates `exp` by a spline whose table covers a fixed interval. The spline's
ring wraps outside that interval, so the protocol relies on a public bound `|z| ≤ T` for every score the inputs can
produce. This file proves that bound for the fixed-point integers the protocol computes:

* `cauchy_schwarz`: `(Σ xᵢ yᵢ)² ≤ (Σ xᵢ²)(Σ yᵢ²)` over `Int`.
* `rope_sqn_le`: the fixed-point RoPE of the protocol (pairs `(x₁ᵢ, x₂ᵢ) ↦ (cᵢ x₁ᵢ - sᵢ x₂ᵢ, sᵢ x₁ᵢ + cᵢ x₂ᵢ)` with
  integer `cᵢ, sᵢ`, the remaining coordinates times `2^FR`) multiplies the squared norm by at most `ρ` when every
  `cᵢ² + sᵢ² ≤ ρ` and `(2^FR)² ≤ ρ`.
* `score_sq_le`: for `q`, `k` with squared norms at most `Nq`, `Nk`, the score of the rotated vectors satisfies
  `z² ≤ ρ² Nq Nk`.
* `score_in_table`: if `T² ≥ ρ² Nq Nk`, the shifted score `z - C` lies in `[-T - C, T - C]`, so a table whose domain
  contains that interval sees no wrapped input.
* `projection_in_table`: a gate input `Σ wᵢ xᵢ` from a public weight row and a norm-bounded activation lies in
  `[-T, T]` for `T² ≥ ‖w‖² Nx` (the Gated-DeltaNet decay and gate splines).

Negative instances: `score_out_of_table_without_norm_bound` (a key above the norm bound gives a score past `T`) and
`rope_norm_grows_with_unnormalized_coefficients` (a coefficient pair with `c² + s² > ρ` breaks `rope_sqn_le`'s
conclusion).

Which link this closes: the protocol's table-domain precondition, from norm bounds on the fixed-point `q`, `k`. The
norm bounds themselves are the RMSNorm gate's output guarantee (`Σ uᵢ² ≤ d` scaled by the gains), not proved here.
-/

namespace Hfhss.MaxFreeSoftmax

open Hfhss.DarkPouw

/-- `Σ xᵢ yᵢ`. -/
def dotZ (k : Nat) (x y : Fin k → Int) : Int := ringSum k (fun i => x i * y i)

/-- `Σ xᵢ²`. -/
def sqn (k : Nat) (x : Fin k → Int) : Int := dotZ k x x

theorem msq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem msq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

theorem dotZ_succ (k : Nat) (x y : Fin (k + 1) → Int) :
    dotZ (k + 1) x y = x 0 * y 0 + dotZ k (fun i => x i.succ) (fun i => y i.succ) := rfl

theorem sqn_nonneg : ∀ (k : Nat) (x : Fin k → Int), 0 ≤ sqn k x
  | 0, _ => Int.le_refl 0
  | k + 1, x => by
    have h := sqn_nonneg k (fun i => x i.succ)
    have h0 : 0 ≤ x 0 * x 0 := msq_nonneg (x 0)
    show 0 ≤ x 0 * x 0 + sqn k (fun i => x i.succ)
    omega

/-- The step of Cauchy–Schwarz: from `S² ≤ X Y` with `X, Y ≥ 0`, `2 a b S ≤ a² Y + b² X`. -/
theorem cs_step (a b S X Y : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : S * S ≤ X * Y) :
    2 * (a * b * S) ≤ a * a * Y + b * b * X := by
  -- X (a² Y + b² X - 2 a b S) = a² (X Y - S²) + (a S - b X)²
  have key : X * (a * a * Y + b * b * X - 2 * (a * b * S)) = a * a * (X * Y - S * S) + (a * S - b * X) * (a * S - b * X) := by
    grind
  have hsq : 0 ≤ (a * S - b * X) * (a * S - b * X) := msq_nonneg _
  have ha : 0 ≤ a * a * (X * Y - S * S) := Int.mul_nonneg (msq_nonneg a) (by omega)
  have hprod : 0 ≤ X * (a * a * Y + b * b * X - 2 * (a * b * S)) := by rw [key]; omega
  rcases Int.lt_or_eq_of_le hX with hXp | hX0
  · have := Int.nonneg_of_mul_nonneg_right hprod hXp
    omega
  · -- X = 0: then S² ≤ 0, so S = 0
    subst hX0
    have hS : S * S ≤ 0 := by simpa using h
    have hS0 : S = 0 := by
      have := msq_nonneg S
      have hss : S * S = 0 := by omega
      exact msq_eq_zero hss
    subst hS0
    have h1 : 0 ≤ a * a * Y := Int.mul_nonneg (msq_nonneg a) hY
    simp only [Int.mul_zero]
    omega

/-- One RoPE pair: `(c x₁ - s x₂)² + (s x₁ + c x₂)² = (c² + s²)(x₁² + x₂²)`. -/
theorem rot2_sq (c s x1 x2 : Int) :
    (c * x1 - s * x2) * (c * x1 - s * x2) + (s * x1 + c * x2) * (s * x1 + c * x2) =
      (c * c + s * s) * (x1 * x1 + x2 * x2) := by
  grind

/-- A vector in the protocol's RoPE layout: first halves `x₁`, second halves `x₂` (`h` pairs), the rest `x₃`. -/
structure RopeVec (h r : Nat) where
  x1 : Fin h → Int
  x2 : Fin h → Int
  x3 : Fin r → Int

def RopeVec.dot {h r : Nat} (x y : RopeVec h r) : Int := dotZ h x.x1 y.x1 + dotZ h x.x2 y.x2 + dotZ r x.x3 y.x3

def RopeVec.sqn {h r : Nat} (x : RopeVec h r) : Int := x.dot x

/-- The fixed-point RoPE of `rope_rows`: pair `i` by `(cᵢ, sᵢ)`, the rest times `one = 2^FR`. -/
def rope {h r : Nat} (c s : Fin h → Int) (one : Int) (x : RopeVec h r) : RopeVec h r where
  x1 := fun i => c i * x.x1 i - s i * x.x2 i
  x2 := fun i => s i * x.x1 i + c i * x.x2 i
  x3 := fun i => one * x.x3 i

/-- `Σ fᵢ ≤ Σ gᵢ` termwise. -/
theorem ringSum_le : ∀ (k : Nat) (f g : Fin k → Int), (∀ i, f i ≤ g i) → ringSum k f ≤ ringSum k g
  | 0, _, _, _ => Int.le_refl 0
  | k + 1, f, g, h => by
    rw [ringSum_succ, ringSum_succ]
    have := ringSum_le k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => h _)
    have := h ⟨0, Nat.zero_lt_succ k⟩
    omega

theorem ringSum_add_int (k : Nat) (f g : Fin k → Int) : ringSum k (fun i => f i + g i) = ringSum k f + ringSum k g :=
  ringSum_add k f g

theorem mul_ringSum_int (a : Int) (k : Nat) (f : Fin k → Int) : a * ringSum k f = ringSum k (fun i => a * f i) :=
  mul_ringSum a k f

/-- **RoPE growth**: with `cᵢ² + sᵢ² ≤ ρ` and `one² ≤ ρ`, `‖rope x‖² ≤ ρ ‖x‖²`. -/
theorem rope_sqn_le {h r : Nat} (c s : Fin h → Int) (one ρ : Int) (hcs : ∀ i, c i * c i + s i * s i ≤ ρ)
    (hone : one * one ≤ ρ) (x : RopeVec h r) : (rope c s one x).sqn ≤ ρ * x.sqn := by
  -- the pair part
  have hpair : dotZ h (rope c s one x).x1 (rope c s one x).x1 + dotZ h (rope c s one x).x2 (rope c s one x).x2 ≤
      ρ * (dotZ h x.x1 x.x1 + dotZ h x.x2 x.x2) := by
    unfold dotZ
    rw [← ringSum_add_int, ← ringSum_add_int, Int.mul_comm, ringSum_mul]
    apply ringSum_le
    intro i
    simp only [rope]
    rw [rot2_sq, Int.mul_comm _ ρ]
    have hn : 0 ≤ x.x1 i * x.x1 i + x.x2 i * x.x2 i := by
      have := msq_nonneg (x.x1 i); have := msq_nonneg (x.x2 i); omega
    exact Int.mul_le_mul_of_nonneg_right (hcs i) hn
  -- the rest
  have hrest : dotZ r (rope c s one x).x3 (rope c s one x).x3 ≤ ρ * dotZ r x.x3 x.x3 := by
    unfold dotZ
    rw [Int.mul_comm, ringSum_mul]
    apply ringSum_le
    intro i
    simp only [rope]
    have e : one * x.x3 i * (one * x.x3 i) = (one * one) * (x.x3 i * x.x3 i) := by grind
    rw [e]
    have := Int.mul_le_mul_of_nonneg_right hone (msq_nonneg (x.x3 i))
    rw [Int.mul_comm ρ] at this
    exact this
  unfold RopeVec.sqn RopeVec.dot
  have e : ρ * (dotZ h x.x1 x.x1 + dotZ h x.x2 x.x2 + dotZ r x.x3 x.x3) =
      ρ * (dotZ h x.x1 x.x1 + dotZ h x.x2 x.x2) + ρ * dotZ r x.x3 x.x3 := by grind
  rw [e]
  omega

/-- Two parts of a Cauchy–Schwarz inequality combine: from `D₁² ≤ X₁ Y₁` and `D₂² ≤ X₂ Y₂` (all `X`, `Y ≥ 0`),
`(D₁ + D₂)² ≤ (X₁ + X₂)(Y₁ + Y₂)`. -/
theorem cs_combine (D1 D2 X1 X2 Y1 Y2 : Int) (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2)
    (h1 : D1 * D1 ≤ X1 * Y1) (h2 : D2 * D2 ≤ X2 * Y2) :
    (D1 + D2) * (D1 + D2) ≤ (X1 + X2) * (Y1 + Y2) := by
  -- the cross term: 2 D₁ D₂ ≤ X₁ Y₂ + X₂ Y₁
  have cross : 2 * (D1 * D2) ≤ X1 * Y2 + X2 * Y1 := by
    rcases Int.lt_or_eq_of_le hX1 with hXp | hX0
    · -- X₁ (X₁ Y₂ + X₂ Y₁ - 2 D₁ D₂) ≥ X₁² Y₂ + D₁² X₂ - 2 X₁ D₁ D₂ ≥ 0
      have st := cs_step X1 D1 D2 X2 Y2 hX2 hY2 h2
      have hD : D1 * D1 * X2 ≤ X1 * Y1 * X2 := Int.mul_le_mul_of_nonneg_right h1 hX2
      have hm : 0 ≤ X1 * (X1 * Y2 + X2 * Y1 - 2 * (D1 * D2)) := by
        have e : X1 * (X1 * Y2 + X2 * Y1 - 2 * (D1 * D2)) =
            (X1 * X1 * Y2 + D1 * D1 * X2 - 2 * (X1 * D1 * D2)) + (X1 * Y1 * X2 - D1 * D1 * X2) := by grind
        rw [e]; omega
      have := Int.nonneg_of_mul_nonneg_right hm hXp
      omega
    · subst hX0
      have hD1 : D1 = 0 := by
        have hz : D1 * D1 ≤ 0 := by simpa using h1
        exact msq_eq_zero (by have := msq_nonneg D1; omega)
      subst hD1
      have := Int.mul_nonneg hX2 hY1
      simp only [Int.zero_mul, Int.mul_zero, Int.zero_add]
      omega
  have e1 : (D1 + D2) * (D1 + D2) = D1 * D1 + 2 * (D1 * D2) + D2 * D2 := by grind
  have e2 : (X1 + X2) * (Y1 + Y2) = X1 * Y1 + (X1 * Y2 + X2 * Y1) + X2 * Y2 := by grind
  rw [e1, e2]
  omega

/-- **Cauchy–Schwarz** over `Int`: the head coordinate and the tail combine by `cs_combine`. -/
theorem cauchy_schwarz : ∀ (k : Nat) (x y : Fin k → Int), dotZ k x y * dotZ k x y ≤ sqn k x * sqn k y
  | 0, _, _ => Int.le_refl 0
  | k + 1, x, y => by
    have ih := cauchy_schwarz k (fun i => x i.succ) (fun i => y i.succ)
    have head : x 0 * y 0 * (x 0 * y 0) ≤ x 0 * x 0 * (y 0 * y 0) := Int.le_of_eq (by grind)
    exact cs_combine _ _ _ _ _ _ (msq_nonneg _) (sqn_nonneg k _) (msq_nonneg _) (sqn_nonneg k _) head ih

theorem ropeVec_sqn_nonneg {h r : Nat} (x : RopeVec h r) : 0 ≤ x.sqn := by
  unfold RopeVec.sqn RopeVec.dot
  have := sqn_nonneg h x.x1; have := sqn_nonneg h x.x2; have := sqn_nonneg r x.x3
  unfold sqn at *
  omega

/-- Cauchy–Schwarz in the RoPE layout. -/
theorem ropeVec_cs {h r : Nat} (x y : RopeVec h r) : x.dot y * x.dot y ≤ x.sqn * y.sqn := by
  unfold RopeVec.sqn RopeVec.dot
  have c1 := cauchy_schwarz h x.x1 y.x1
  have c2 := cauchy_schwarz h x.x2 y.x2
  have c3 := cauchy_schwarz r x.x3 y.x3
  have n1 := sqn_nonneg h x.x1; have n2 := sqn_nonneg h x.x2; have n3 := sqn_nonneg r x.x3
  have m1 := sqn_nonneg h y.x1; have m2 := sqn_nonneg h y.x2; have m3 := sqn_nonneg r y.x3
  unfold sqn at *
  have c12 := cs_combine _ _ _ _ _ _ n1 n2 m1 m2 c1 c2
  exact cs_combine _ _ _ _ _ _ (by omega) n3 (by omega) m3 c12 c3

/-- **The score bound**: with `‖q‖² ≤ Nq`, `‖k‖² ≤ Nk` and the RoPE coefficients of `rope_sqn_le` (for both
positions), the integer score `z = rope(q) · rope(k)` satisfies `z² ≤ ρ² Nq Nk`. -/
theorem score_sq_le {h r : Nat} (cq sq ck sk : Fin h → Int) (one ρ Nq Nk : Int)
    (hq : ∀ i, cq i * cq i + sq i * sq i ≤ ρ) (hk : ∀ i, ck i * ck i + sk i * sk i ≤ ρ) (hone : one * one ≤ ρ)
    (q k : RopeVec h r) (hNq : q.sqn ≤ Nq) (hNk : k.sqn ≤ Nk) :
    let z := (rope cq sq one q).dot (rope ck sk one k)
    z * z ≤ ρ * Nq * (ρ * Nk) := by
  intro z
  have cs := ropeVec_cs (rope cq sq one q) (rope ck sk one k)
  have rq := rope_sqn_le cq sq one ρ hq hone q
  have rk := rope_sqn_le ck sk one ρ hk hone k
  have hρ : 0 ≤ ρ := Int.le_trans (msq_nonneg one) hone
  have sk0 := ropeVec_sqn_nonneg (rope ck sk one k)
  have a : (rope cq sq one q).sqn ≤ ρ * Nq := Int.le_trans rq (Int.mul_le_mul_of_nonneg_left hNq hρ)
  have b : (rope ck sk one k).sqn ≤ ρ * Nk := Int.le_trans rk (Int.mul_le_mul_of_nonneg_left hNk hρ)
  have hNq0 : 0 ≤ ρ * Nq := Int.le_trans (ropeVec_sqn_nonneg _) a
  exact Int.le_trans cs (Int.mul_le_mul a b sk0 hNq0)

/-- From `z² ≤ T²` with `T ≥ 0`: `-T ≤ z ≤ T`. -/
theorem abs_le_of_sq_le (z T : Int) (hT : 0 ≤ T) (h : z * z ≤ T * T) : -T ≤ z ∧ z ≤ T := by
  constructor
  · apply Int.not_lt.mp
    intro hlt
    have : T * T < z * z := by
      have h1 : 0 ≤ T := hT
      have h2 : T < -z := by omega
      have := Int.mul_self_lt_mul_self h1 h2
      grind
    omega
  · apply Int.not_lt.mp
    intro hlt
    have := Int.mul_self_lt_mul_self hT hlt
    omega

/-- **Table domain**: if `T² ≥ ρ² Nq Nk` (`T ≥ 0`), the exp table's integer input `z - C` lies in
`[-T - C, T - C]` for every `q`, `k` within the norm bounds. A table whose domain contains that interval (the
protocol's `Shape::exp_table`, two buckets to spare) never sees a wrapped input. -/
theorem score_in_table {h r : Nat} (cq sq ck sk : Fin h → Int) (one ρ Nq Nk T C : Int)
    (hq : ∀ i, cq i * cq i + sq i * sq i ≤ ρ) (hk : ∀ i, ck i * ck i + sk i * sk i ≤ ρ) (hone : one * one ≤ ρ)
    (hT : 0 ≤ T) (hTb : ρ * Nq * (ρ * Nk) ≤ T * T)
    (q k : RopeVec h r) (hNq : q.sqn ≤ Nq) (hNk : k.sqn ≤ Nk) :
    -T - C ≤ (rope cq sq one q).dot (rope ck sk one k) - C ∧ (rope cq sq one q).dot (rope ck sk one k) - C ≤ T - C := by
  have := score_sq_le cq sq ck sk one ρ Nq Nk hq hk hone q k hNq hNk
  have ⟨lo, hi⟩ := abs_le_of_sq_le _ T hT (Int.le_trans this hTb)
  omega

/-- **Gate-table domain** for a public projection: a gate input `a = Σ wᵢ xᵢ` with `‖x‖² ≤ Nx` (the RMSNorm output
times its public gains) and the public weight row `w` lies in `[-T, T]` whenever `T² ≥ ‖w‖² Nx`. The Gated-DeltaNet
decode's `alpha` and `beta` splines (`gdn.rs`) read such inputs. -/
theorem projection_in_table (k : Nat) (w x : Fin k → Int) (Nx T : Int) (hT : 0 ≤ T) (hx : sqn k x ≤ Nx)
    (hTb : sqn k w * Nx ≤ T * T) : -T ≤ dotZ k w x ∧ dotZ k w x ≤ T := by
  have cs := cauchy_schwarz k w x
  have hw := sqn_nonneg k w
  have : sqn k w * sqn k x ≤ sqn k w * Nx := Int.mul_le_mul_of_nonneg_left hx hw
  exact abs_le_of_sq_le _ T hT (Int.le_trans cs (Int.le_trans this hTb))

/-! ## Negative instances -/

/-- Without the norm bound on `k`, the score leaves `[-T, T]`: one coordinate, no rotation (`h = 0`), `ρ = 1`,
`Nq = Nk = T = 1` (so `ρ² Nq Nk ≤ T²` holds), `q = 1` within its bound, but `k = 2` (squared norm `4 > Nk`); the
score `2` is outside `[-T, T]`, so `score_in_table`'s conclusion fails exactly when `hNk` does. -/
theorem score_out_of_table_without_norm_bound :
    let q : RopeVec 0 1 := ⟨Fin.elim0, Fin.elim0, fun _ => 1⟩
    let k : RopeVec 0 1 := ⟨Fin.elim0, Fin.elim0, fun _ => 2⟩
    let T : Int := 1
    (1 : Int) * 1 * (1 * 1) ≤ T * T ∧ q.sqn ≤ 1 ∧ ¬ k.sqn ≤ 1 ∧
      ¬ (-T ≤ (rope Fin.elim0 Fin.elim0 1 q).dot (rope Fin.elim0 Fin.elim0 1 k) ∧
        (rope Fin.elim0 Fin.elim0 1 q).dot (rope Fin.elim0 Fin.elim0 1 k) ≤ T) := by
  decide

/-- A coefficient pair with `c² + s² > ρ` grows the norm past `ρ ‖x‖²`: `(c, s) = (1, 1)`, `ρ = 1`, `x = (1, 0)`. -/
theorem rope_norm_grows_with_unnormalized_coefficients :
    let x : RopeVec 1 0 := ⟨fun _ => 1, fun _ => 0, Fin.elim0⟩
    (rope (fun _ => 1) (fun _ => 1) 1 x).sqn = 2 ∧ x.sqn = 1 ∧ ¬ (rope (fun _ => 1) (fun _ => 1) 1 x).sqn ≤ 1 * x.sqn := by
  decide

end Hfhss.MaxFreeSoftmax
