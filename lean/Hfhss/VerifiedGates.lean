import Lean
import Hfhss.AuthenticatedShares

/-!
# Verified nonlinear gates of the 3-custodian Bonsai path (`VerifiedGates.lean`)

Models `crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/vgates.rs`.

1. **Field-linear truncation is exact up to a carry** (`trunc_lin_exact`). The opening `z = (V + u) mod p`
   with `V ∈ [0, H)`, `p = 2H + 1`, unwraps as `V = z - U`, `U = u - p [u > H] [z < H]`
   (`opening_unwrap`), and `⌊(z + h)/d⌋ - ⌊U/d⌋` is `⌊(V + h)/d⌋` or one more (`floor_sub_carry`).
2. **Range check** (`Party::range_check`): if the accepted run gives `y₁ ∈ [0, m]`, the honest run differs by at
   most one and is `⌊W/d⌋ + c`, then `W ∈ [-2d, (m + 2) d)` (`range_check_sound`). Outside the truncation domain
   (`V ∈ [H, p)`) the honest run's output is `≥ 3` or `≤ -2` in both unwrap branches, so it cannot pass
   (`range_out_of_domain_hi`, `range_out_of_domain_lo`).
3. **Polynomial checks** (`Party::poly_check`): over any field, `∏ (x - r) = 0` forces `x` to be a root
   (`root_poly_zero`); the carry check uses roots `{-1, 0, 1}`, the range check `{0, 1, 2}`.
4. **Power-tuple algebra and the sacrifice counterexample.** The public-coefficient expansion of `x³` and `x²` from
   `e = x - α` (`cube_expansion`, `square_expansion`), the sacrifice identity (`power_sacrifice_eq`), and a concrete
   `Fp61` instance in which a dealer's bad cube term makes the range polynomial vanish at the out-of-range value
   `x = 7` while the sacrifice relation does not (`rejects_range_tuple_sacrifice`).
-/

namespace Hfhss

elab "#falsifier_vg " id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let env ← Lean.getEnv
  let some ci := env.find? declName
    | throwError "unknown declaration '{declName}'"
  let axioms ← Lean.collectAxioms declName
  for ax in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "#falsifier_vg audit failed: '{declName}' depends on disallowed axiom '{ax}'"
  if ci.type.isConstOf ``True then
    throwError "#falsifier_vg audit failed: '{declName}' has trivial type True"
  if let some (a, b) := ci.type.eqOrIff? then
    if a == b then
      throwError "#falsifier_vg audit failed: '{declName}' has reflexive type"

namespace VerifiedGates

/-! ## 1. Field-linear truncation -/

private theorem divmod (a d : Int) (hd : 0 < d) : a % d + d * (a / d) = a :=
  ((Int.ediv_emod_unique (a := a) (r := a % d) (q := a / d) hd).mp ⟨rfl, rfl⟩).1

/-- `⌊a/d⌋ - ⌊b/d⌋` is `⌊(a - b)/d⌋` or one more. -/
theorem floor_sub_carry (a b d : Int) (hd : 0 < d) :
    a / d - b / d = (a - b) / d ∨ a / d - b / d = (a - b) / d + 1 := by
  have ha := divmod a d hd
  have hb := divmod b d hd
  have ra0 := Int.emod_nonneg a (Int.ne_of_gt hd)
  have rb0 := Int.emod_nonneg b (Int.ne_of_gt hd)
  have ra1 := Int.emod_lt_of_pos a hd
  have rb1 := Int.emod_lt_of_pos b hd
  by_cases hc : b % d ≤ a % d
  · have := (Int.ediv_emod_unique (a := a - b) (r := a % d - b % d) (q := a / d - b / d) hd).mpr
      ⟨by simp only [Int.mul_sub]; omega, by omega, by omega⟩
    left; omega
  · have := (Int.ediv_emod_unique (a := a - b) (r := a % d - b % d + d) (q := a / d - b / d - 1) hd).mpr
      ⟨by simp only [Int.mul_sub, Int.mul_one]; omega, by omega, by omega⟩
    right; omega

/-- The dealer's unwrap of the opening (`Party::trunc_lin`): with `V + u = z + p w` (`w ∈ {0,1}`, `z ∈ [0, p)`),
    `V = z - (u - p [u > H] [z < H])`. -/
theorem opening_unwrap (p H V u z w : Int) (hp : p = 2 * H + 1) (_hH : 0 < H) (hV0 : 0 ≤ V) (hV : V < H)
    (_hu0 : 0 ≤ u) (hu : u < p) (hz0 : 0 ≤ z) (_hz : z < p) (hw : w = 0 ∨ w = 1) (hrel : V + u = z + p * w) :
    V = z - (u - p * (if H < u then (if z < H then 1 else 0) else 0)) := by
  rcases hw with rfl | rfl <;> by_cases h1 : H < u <;> by_cases h2 : z < H <;> simp [h1, h2] <;> omega

/-- **Field-linear truncation is exact up to a carry**: the output `⌊(z + h)/d⌋ - ⌊U/d⌋` equals
    `⌊(V + h)/d⌋` or `⌊(V + h)/d⌋ + 1`. -/
theorem trunc_lin_exact (p H V u z w h d : Int) (hp : p = 2 * H + 1) (hH : 0 < H) (hV0 : 0 ≤ V) (hV : V < H)
    (hu0 : 0 ≤ u) (hu : u < p) (hz0 : 0 ≤ z) (hz : z < p) (hw : w = 0 ∨ w = 1) (hrel : V + u = z + p * w)
    (hd : 0 < d) :
    let U := u - p * (if H < u then (if z < H then 1 else 0) else 0)
    (z + h) / d - U / d = (V + h) / d ∨ (z + h) / d - U / d = (V + h) / d + 1 := by
  intro U
  have hv := opening_unwrap p H V u z w hp hH hV0 hV hu0 hu hz0 hz hw hrel
  have hvh : V + h = (z + h) - U := by simp only [U]; omega
  rw [hvh]
  exact floor_sub_carry (z + h) U d hd

/-! ## 2. Range check -/

private theorem le_div_bound {W d q : Int} (hd : 0 < d) (hq : W / d = q) : d * q ≤ W ∧ W < d * q + d := by
  have h := divmod W d hd
  have r0 := Int.emod_nonneg W (Int.ne_of_gt hd)
  have r1 := Int.emod_lt_of_pos W hd
  subst hq
  omega

/-- **Range-check soundness (in domain).** Accepted `y₁ ∈ [0, m]`, honest `y₂ = ⌊W/d⌋ + c` with `c ∈ {0,1}` and
    `|y₁ - y₂| ≤ 1` imply `W ∈ [-2d, (m + 2) d)`. -/
theorem range_check_sound (W d m y1 y2 c : Int) (hd : 0 < d) (h1 : 0 ≤ y1 ∧ y1 ≤ m)
    (h12 : y1 - y2 ≤ 1 ∧ y2 - y1 ≤ 1) (hc : c = 0 ∨ c = 1) (hy2 : y2 = W / d + c) :
    -2 * d ≤ W ∧ W < (m + 2) * d := by
  have ⟨hlo, hhi⟩ := le_div_bound (W := W) (q := W / d) hd rfl
  have qlo : -2 ≤ W / d := by omega
  have qhi : W / d ≤ m + 1 := by omega
  have m1 : d * (-2) ≤ d * (W / d) := Int.mul_le_mul_of_nonneg_left qlo (Int.le_of_lt hd)
  have m2 : d * (W / d) ≤ d * (m + 1) := Int.mul_le_mul_of_nonneg_left qhi (Int.le_of_lt hd)
  constructor
  · have : d * (-2) = -2 * d := by rw [Int.mul_comm]
    omega
  · have : (m + 2) * d = d * (m + 1) + d := by rw [Int.mul_comm, Int.mul_add, Int.mul_add, Int.mul_one]; omega
    omega

private theorem off_div_ge (d off : Int) (hd : 0 < d) (hdle : d ≤ 2 ^ 55) (hoff : off = 2 ^ 58)
    (hdiv : off % d = 0) : 8 ≤ off / d := by
  have h := divmod off d hd
  rw [hdiv] at h
  have hq0 : 0 ≤ off / d := Int.ediv_nonneg (by rw [hoff]; decide) (Int.le_of_lt hd)
  rcases Int.lt_or_le (off / d) 8 with hq | hq
  · have hq' : off / d ≤ 7 := by omega
    have := Int.mul_le_mul hdle hq' hq0 (by decide)
    omega
  · exact hq

/-- **Out of domain, `u ≤ H` branch**: `V ∈ [H, p)`, `H ≥ 2^59`, `d = 2^s ≤ 2^55`, offset `2^58`: the honest run
    outputs `⌊V/d⌋ + c - 2^58/d ≥ 3`, outside the accepted roots `{0, 1, 2}` widened by one. -/
theorem range_out_of_domain_hi (V H d off c : Int) (hH : 2 ^ 59 ≤ H) (hV : H ≤ V) (hd : 0 < d) (hdle : d ≤ 2 ^ 55)
    (hoff : off = 2 ^ 58) (hdiv : off % d = 0) (hc : c = 0 ∨ c = 1) : 3 ≤ V / d + c - off / d := by
  have h8 := off_div_ge d off hd hdle hoff hdiv
  have ⟨vlo, vhi⟩ := le_div_bound (W := V) (q := V / d) hd rfl
  have ⟨olo, ohi⟩ := le_div_bound (W := off) (q := off / d) hd rfl
  -- V ≥ 2^59 = 2 off, so d (V/d) > V - d ≥ 2 off - d ≥ 2 d (off/d) - d.
  have : d * (off / d + off / d - 1) < d * (V / d + 1) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]; omega
  have hlt := Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hd)
  omega

/-- **Out of domain, wrapped branch**: `V - p ∈ [-H - 1, 0)`: the honest run outputs
    `⌊(V - p)/d⌋ + c - 2^58/d ≤ -2`. -/
theorem range_out_of_domain_lo (V p d off c : Int) (hV : V < p) (hd : 0 < d) (hdle : d ≤ 2 ^ 55) (hoff : off = 2 ^ 58)
    (hdiv : off % d = 0) (hc : c = 0 ∨ c = 1) : (V - p) / d + c - off / d ≤ -2 := by
  have h8 := off_div_ge d off hd hdle hoff hdiv
  have ⟨vlo, _⟩ := le_div_bound (W := V - p) (q := (V - p) / d) hd rfl
  have : d * ((V - p) / d) < d * 0 := by omega
  have hneg := Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hd)
  omega

/-- **Mode B carry recovery** (`ModeBCustodian::run`): with the low part `e' ∈ (0, 2d)` (`d = Delta/4`; the plan's
    noise bound), the verified floor's carry `c`, and the remainder `rem = e' - 4 d c`, the floor of `(rem + d)/d`
    (plus its own carry `c₂`) lies in `{1, 2, 3}` when `c = 0` and in `{-3, -2, -1}` when `c = 1`, so the two cases
    are separated and an interpolation polynomial recovers `c`. -/
theorem carry_classes (e d c c2 : Int) (hd : 0 < d) (he0 : 0 < e) (he1 : e < 2 * d) (hc : c = 0 ∨ c = 1)
    (hc2 : c2 = 0 ∨ c2 = 1) :
    let g := (e - 4 * d * c + d) / d + c2
    (c = 0 → 1 ≤ g ∧ g ≤ 3) ∧ (c = 1 → -3 ≤ g ∧ g ≤ -1) := by
  intro g
  have ⟨lo, hi⟩ := le_div_bound (W := e - 4 * d * c + d) (q := (e - 4 * d * c + d) / d) hd rfl
  have key : ∀ q : Int, d * q ≤ e - 4 * d * c + d → e - 4 * d * c + d < d * q + d →
      (c = 0 → 1 ≤ q ∧ q ≤ 2) ∧ (c = 1 → -3 ≤ q ∧ q ≤ -2) := by
    intro q h1 h2
    have m1 := Int.mul_le_mul_of_nonneg_left (show (0 : Int) ≤ 0 from Int.le_refl 0) (Int.le_of_lt hd)
    constructor
    · intro h0; subst h0
      have hq1 : 0 < q := by
        rcases Int.lt_or_le 0 q with h | h
        · exact h
        · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd); omega
      have hq2 : q < 3 := by
        rcases Int.lt_or_le q 3 with h | h
        · exact h
        · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd); omega
      omega
    · intro h0; subst h0
      have hq1 : -4 < q := by
        rcases Int.lt_or_le (-4) q with h | h
        · exact h
        · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd); omega
      have hq2 : q < -1 := by
        rcases Int.lt_or_le q (-1) with h | h
        · exact h
        · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd); omega
      omega
  have k := key _ lo hi
  constructor
  · intro h0; have := k.1 h0; simp only [g]; omega
  · intro h1; have := k.2 h1; simp only [g]; omega

end VerifiedGates

/-! ## 3. Polynomial checks over any field -/

namespace FinFieldSpec

variable {E : Type} [DecidableEq E] (F : FinFieldSpec E)

theorem mul_eq_zero_cases {a b : E} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    apply mul_left_cancel F ha
    rw [h, mul_zero F]

/-- **Polynomial check**: `∏_{r ∈ roots} (x - r) = 0` forces `x ∈ roots`. -/
theorem root_poly_zero : ∀ (roots : List E) (x : E),
    listProd F (roots.map (fun r => F.sub x r)) = F.zero → x ∈ roots
  | [], x, h => by
    simp [List.map, listProd] at h
    exact absurd h F.one_ne_zero
  | r :: rs, x, h => by
    simp only [List.map, listProd] at h
    rcases mul_eq_zero_cases F h with h1 | h2
    · exact List.mem_cons.mpr (Or.inl (eq_of_sub_eq_zero F h1))
    · exact List.mem_cons.mpr (Or.inr (root_poly_zero rs x h2))

end FinFieldSpec

namespace VerifiedGates

/-! ## 4. Power tuples over `Fp61` -/

/-- `x³` from the opened `e = x - α` and the tuple `(α, α², α³)`. -/
theorem cube_expansion (e α : Fp61) :
    (e + α) ^ 3 = e ^ 3 + 3 * e ^ 2 * α + 3 * e * α ^ 2 + α ^ 3 := by
  grind

theorem square_expansion (e α : Fp61) : (e + α) ^ 2 = e ^ 2 + 2 * e * α + α ^ 2 := by
  grind

/-- Sacrifice of a power tuple (`α2 = α² + δ₂`, `α'2 = α'² + δ₂'`): with `ρ = tα - α'`,
    `t² α2 - (ρ² + 2ρα' + α'2) = t² δ₂ - δ₂'`. -/
theorem power_sacrifice_eq (t α α' δ2 δ2' : Fp61) :
    t ^ 2 * (α ^ 2 + δ2) - ((t * α - α') ^ 2 + 2 * (t * α - α') * α' + (α' ^ 2 + δ2')) = t ^ 2 * δ2 - δ2' := by
  grind

/-- The range polynomial `x(x - 1)(x - 2)` as the dealt-tuple expansion: `x³ - 3x² + 2x` evaluated through
    `x^j = Σ binom(j,i) e^(j-i) α^i` with possibly wrong tuple entries `α2`, `α3`. -/
def rangeResidual (e α α2 α3 : Fp61) : Fp61 :=
  (e ^ 3 + 3 * e ^ 2 * α + 3 * e * α2 + α3) - 3 * (e ^ 2 + 2 * e * α + α2) + 2 * (e + α)

/-- Cube relation of the sacrifice: `t³ α3 - (ρ + α')³` with `ρ = tα - α'` and an honest second tuple. -/
def cubeSacrifice (t α α' α3 : Fp61) : Fp61 :=
  t ^ 3 * α3 - ((t * α - α') ^ 3 + 3 * (t * α - α') ^ 2 * α' + 3 * (t * α - α') * α' ^ 2 + α' ^ 3)

/-- **Counterexample: the range-tuple sacrifice is load-bearing.** The out-of-range value `x = 7` (`e = 4`, `α = 3`) makes the
    honest residual `7 · 6 · 5 = 210`; a dealer who replaces `α³ = 27` by `27 - 210` makes the range check accept,
    and the sacrifice relation (`t = 2`, `α' = 1`) rejects it. -/
theorem rejects_range_tuple_sacrifice :
    rangeResidual 4 3 9 27 = 210 ∧
    rangeResidual 4 3 9 (27 - 210) = 0 ∧
    cubeSacrifice 2 3 1 27 = 0 ∧
    cubeSacrifice 2 3 1 (27 - 210) ≠ 0 := by
  decide

end VerifiedGates

#falsifier_vg VerifiedGates.floor_sub_carry
#falsifier_vg VerifiedGates.opening_unwrap
#falsifier_vg VerifiedGates.trunc_lin_exact
#falsifier_vg VerifiedGates.range_check_sound
#falsifier_vg VerifiedGates.range_out_of_domain_hi
#falsifier_vg VerifiedGates.range_out_of_domain_lo
#falsifier_vg VerifiedGates.carry_classes
#falsifier_vg FinFieldSpec.root_poly_zero
#falsifier_vg VerifiedGates.cube_expansion
#falsifier_vg VerifiedGates.power_sacrifice_eq
#falsifier_vg VerifiedGates.rejects_range_tuple_sacrifice

end Hfhss

/-- info: 'Hfhss.VerifiedGates.trunc_lin_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.trunc_lin_exact

/-- info: 'Hfhss.VerifiedGates.range_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.range_check_sound

/-- info: 'Hfhss.VerifiedGates.range_out_of_domain_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.range_out_of_domain_hi

/-- info: 'Hfhss.VerifiedGates.range_out_of_domain_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.range_out_of_domain_lo

/-- info: 'Hfhss.VerifiedGates.carry_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.carry_classes

/-- info: 'Hfhss.FinFieldSpec.root_poly_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.root_poly_zero

/-- info: 'Hfhss.VerifiedGates.rejects_range_tuple_sacrifice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.rejects_range_tuple_sacrifice
