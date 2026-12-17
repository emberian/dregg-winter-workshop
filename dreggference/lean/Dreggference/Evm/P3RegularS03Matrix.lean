-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3RegularS03

/-!
# What the S03 round evaluator's matrix blocks compute

After the constant block, `P3NativeRegular` evaluates the round gates' matrix reading in three
`Ln` blocks around the shift and lane tables:

* `ports` writes the port agreements `Σ_{p<42} Pu_p Pv_p` at `0xa00` and `Σ_{p<48} Pu_p Pv_p` at
  `0xa20` (`Pu`, `Pv` the equality weights of the six port coordinates `u[16:22]`, `v[16:22]`).
  Expanded in the twelve coordinates each product has 4,096 monomials, too many for the kernel,
  so `ports_full`/`ports_all` decide the identity in the per-bit atoms `(1 + x)(1 + y)` and `x y`
  (`1 + x + y` is their sum in characteristic two): 42 and 48 monomials.
* `roundSums` writes the cells' agreement `Σ_c U_c V_c` at `0xa40` and the successor agreement
  `Σ_c U_c V_{c'}` at `0xa60` over `s03Cells` (`roundSums_same`, `roundSums_next`), from the port
  agreements and the round weights of the high three round coordinates (`eqs` at `0x1800`,
  `0x1c00`) and the low two.
* `close` writes at `0xc40` the stencils weighted by those agreements, which is
  `krMatrixClosed s03Cells` (`close_matrix`) once the lanes block has left `krSame` and
  `Σ_j L_j W_j` and the shift table its entry 0, `opCorr U V .id`.
-/

namespace Dreggference.Evm.P3RegularS03
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape
open scoped Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3WideLine
open Dreggference.Evm.P3PolyNorm
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3S03Graph (firstRound)
set_option autoImplicit false

/-! ## Sums over the cells, by port and round -/

section Cells
variable {R : Type} [LawfulIntegralDomain R]

/-- The port agreement over the first `n` ports. -/
def portSum (Pu Pv : List R) (n : Nat) : R := total ((List.range n).map fun p => mul (tab Pu p) (tab Pv p))

/-- **A cell agreement splits by port and round**: the cells of rounds `t` below 12 run the 42
full ports, the later ones all 48. -/
theorem s03Cells_pair (Ru Pu Rv Pv : List R) (hRu : Ru.length = 5) (hRv : Rv.length = 5) (k : Nat) (hk : k ≤ 1) :
    total (s03Cells.map fun x => mul (tab (Ru ++ Pu) x.1) (tab (Rv ++ Pv) (x.1 + k))) =
      total ((List.range 24).map fun t =>
        mul (if t < 12 then portSum Pu Pv 42 else portSum Pu Pv 48) (mul (tab Ru t) (tab Rv (t + k)))) := by
  let r : Nat → R := fun t => mul (tab Ru t) (tab Rv (t + k))
  let q : Nat → R := fun p => mul (tab Pu p) (tab Pv p)
  have inner : ∀ p, total ((List.range' (firstRound p) (24 - firstRound p)).map fun t =>
      mul (tab (Ru ++ Pu) (32 * p + t)) (tab (Rv ++ Pv) (32 * p + t + k))) =
      mul (q p) (if p < 42 then total ((List.range 24).map r) else total ((List.range 12).map fun t => r (12 + t))) :=
    fun p => by
      have e : ∀ l : List Nat, (∀ t ∈ l, t < 24) → total (l.map fun t =>
          mul (tab (Ru ++ Pu) (32 * p + t)) (tab (Rv ++ Pv) (32 * p + t + k))) = mul (q p) (total (l.map r)) :=
        fun l hl => by
          rw [← total_map_mul_left]
          apply total_map_congr
          intro t ht
          have := hl t ht
          rw [tab_cell32 Ru Pu hRu p t (by omega), show 32 * p + t + k = 32 * p + (t + k) by omega,
            tab_cell32 Rv Pv hRv p (t + k) (by omega)]
          show mul (mul (tab Ru t) (tab Pu p)) (mul (tab Rv (t + k)) (tab Pv p)) =
            mul (mul (tab Pu p) (tab Pv p)) (mul (tab Ru t) (tab Rv (t + k)))
          ac_rfl
      have hfr : firstRound p = if p < 42 then 0 else 12 := by unfold firstRound; rfl
      rw [hfr]
      by_cases hp : p < 42
      · rw [if_pos hp, if_pos hp, show 24 - 0 = 24 from rfl, e _ fun t ht => by
          have := List.mem_range'_1.1 ht; omega, show List.range' 0 24 = List.range 24 by decide]
      · rw [if_neg hp, if_neg hp, show 24 - 12 = 12 from rfl, e _ fun t ht => by
          have := List.mem_range'_1.1 ht; omega, range'_12, List.map_map]
        rfl
  have hL : total (s03Cells.map fun x => mul (tab (Ru ++ Pu) x.1) (tab (Rv ++ Pv) (x.1 + k))) =
      add (mul (total ((List.range 42).map q)) (total ((List.range 24).map r)))
        (mul (total ((List.range 6).map fun i => q (42 + i))) (total ((List.range 12).map fun t => r (12 + t)))) := by
    unfold s03Cells
    rw [total_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [total_map_congr fun p _ => inner p, show (48 : Nat) = 42 + 6 from rfl, total_range_add,
      total_map_congr (l := List.range 42) (g := fun p => mul (q p) (total ((List.range 24).map r)))
        fun p hp => by rw [if_pos (List.mem_range.1 hp)],
      total_map_congr (l := List.range 6) (g := fun i => mul (q (42 + i)) (total ((List.range 12).map fun t => r (12 + t))))
        fun i _ => by rw [if_neg (by omega)],
      total_map_mul_right, total_map_mul_right]
  have hR : total ((List.range 24).map fun t =>
        mul (if t < 12 then portSum Pu Pv 42 else portSum Pu Pv 48) (mul (tab Ru t) (tab Rv (t + k)))) =
      add (mul (portSum Pu Pv 42) (total ((List.range 12).map r)))
        (mul (portSum Pu Pv 48) (total ((List.range 12).map fun t => r (12 + t)))) := by
    have h1 : total ((List.range 12).map fun t =>
        mul (if t < 12 then portSum Pu Pv 42 else portSum Pu Pv 48) (mul (tab Ru t) (tab Rv (t + k)))) =
        mul (portSum Pu Pv 42) (total ((List.range 12).map r)) := by
      rw [← total_map_mul_left]
      exact total_map_congr fun t ht => by rw [if_pos (List.mem_range.1 ht)]
    have h2 : total ((List.range 12).map fun t =>
        mul (if 12 + t < 12 then portSum Pu Pv 42 else portSum Pu Pv 48) (mul (tab Ru (12 + t)) (tab Rv (12 + t + k)))) =
        mul (portSum Pu Pv 48) (total ((List.range 12).map fun t => r (12 + t))) := by
      rw [← total_map_mul_left]
      exact total_map_congr fun t _ => by rw [if_neg (by omega)]
    rw [show (24 : Nat) = 12 + 12 from rfl, total_range_add, h1, h2]
  rw [hL, hR, show (24 : Nat) = 12 + 12 from rfl, total_range_add]
  have h48 : portSum Pu Pv 48 = add (total ((List.range 42).map q)) (total ((List.range 6).map fun i => q (42 + i))) := by
    unfold portSum
    rw [show (48 : Nat) = 42 + 6 from rfl, total_range_add]
  rw [h48, show portSum Pu Pv 42 = total ((List.range 42).map q) from rfl]
  generalize total ((List.range 42).map q) = A
  generalize total ((List.range 6).map fun i => q (42 + i)) = B
  generalize total ((List.range 12).map r) = C
  generalize total ((List.range 12).map fun t => r (12 + t)) = D
  rw [left_distrib, right_distrib]
  ac_rfl

end Cells

#assert_std_axioms s03Cells_pair

/-! ## The port agreements -/

def xA (i : Nat) : Nat := 0x400 + 32 * (16 + i)
def yA (i : Nat) : Nat := 0x6c0 + 32 * (16 + i)

/-- The atoms of the ports block: `n < 6` its expression `1 + (x_n + y_n)`, `6 + i` the product
`(1 + x_i)(1 + y_i)`, `12 + i` the product `x_i y_i`, each as the block writes it. -/
def portAtom (n : Nat) : Px :=
  if n < 6 then .a .o (.a (.v (xA n)) (.v (yA n)))
  else if n < 12 then .m (.a .o (.v (xA (n - 6)))) (.a .o (.v (yA (n - 6))))
  else .m (.v (xA (n - 12))) (.v (yA (n - 12)))

/-- The block's two words, over its atoms. -/
def eB (i : Nat) : Px := .v i
def zB (i : Nat) : Px := .v (6 + i)
def oB (i : Nat) : Px := .v (12 + i)
def t0S : Px := .m (.m (eB 0) (eB 1)) (eB 2)
def t1S : Px := .m t0S (eB 3)
def t2S : Px := .m (.m t1S (eB 4)) (zB 5)
def t3S : Px := .m (oB 5) (zB 4)
def t4S : Px := .m (.m (oB 3) (eB 0)) (.m (zB 1) (zB 2))
def allS : Px := .a t2S (.m t1S t3S)
def fullS : Px := .a t2S (.m t3S (.a t4S (.m t0S (zB 3))))

theorem ports_shape :
    toPx (lsub P3NativeRegular.ports .ld 0xa00) = fullS.subst portAtom ∧
      toPx (lsub P3NativeRegular.ports .ld 0xa20) = allS.subst portAtom := by
  decide +kernel

/-- `1 + x + y` as the sum of the two products. -/
def splitE (n : Nat) : Px := if n < 6 then .a (zB n) (oB n) else .v n

/-- A port's weight pair over the atoms: bit `i` of `p` picks `x_i y_i` or `(1 + x_i)(1 + y_i)`. -/
def pw : List Nat → Nat → Px
  | [], _ => .o
  | i :: is, p => .m (if p % 2 = 1 then oB i else zB i) (pw is (p / 2))

theorem full_nf : (fullS.subst splitE).nf = (Px.sum ((List.range 42).map (pw (List.range 6)))).nf := by
  decide +kernel

theorem all_nf : (allS.subst splitE).nf = (Px.sum ((List.range 48).map (pw (List.range 6)))).nf := by
  decide +kernel

section Ports
variable (ρ : Nat → F)

/-- The atoms' values. -/
def atomV (n : Nat) : F := (portAtom n).eval ρ

theorem splitE_fix (n : Nat) : (splitE n).eval (atomV ρ) = atomV ρ n := by
  unfold splitE
  by_cases h : n < 6
  · rw [if_pos h]
    show add (atomV ρ (6 + n)) (atomV ρ (12 + n)) = atomV ρ n
    unfold atomV portAtom
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h,
      show 6 + n - 6 = n by omega, show 12 + n - 12 = n by omega]
    show add (mul (add one (ρ (xA n))) (add one (ρ (yA n)))) (mul (ρ (xA n)) (ρ (yA n))) =
      add one (add (ρ (xA n)) (ρ (yA n)))
    generalize ρ (xA n) = x
    generalize ρ (yA n) = y
    simp only [left_distrib, right_distrib, LawfulCommRing.one_mul, LawfulCommRing.mul_one]
    rw [show add (add (add one x) (add y (mul x y))) (mul x y) =
      add (add one (add x y)) (add (mul x y) (mul x y)) by ac_rfl, two_F, add_zero]
  · rw [if_neg h]
    rfl

theorem pw_eval : ∀ (is : List Nat), (∀ i ∈ is, i < 6) → ∀ p : Nat,
    (pw is p).eval (atomV ρ) = mul (tab (is.map fun i => ρ (xA i)) p) (tab (is.map fun i => ρ (yA i)) p)
  | [], _, _ => (LawfulCommRing.mul_one _).symm
  | i :: is, h, p => by
    have hi := h i List.mem_cons_self
    show mul (Px.eval (atomV ρ) (if p % 2 = 1 then oB i else zB i)) ((pw is (p / 2)).eval (atomV ρ)) =
      mul (mul (if p % 2 = 1 then ρ (xA i) else add one (ρ (xA i))) (tab (is.map fun i => ρ (xA i)) (p / 2)))
        (mul (if p % 2 = 1 then ρ (yA i) else add one (ρ (yA i))) (tab (is.map fun i => ρ (yA i)) (p / 2)))
    rw [pw_eval is (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    have ho : Px.eval (atomV ρ) (oB i) = mul (ρ (xA i)) (ρ (yA i)) := by
      show (portAtom (12 + i)).eval ρ = _
      unfold portAtom
      rw [if_neg (by omega), if_neg (by omega), show 12 + i - 12 = i by omega]
      rfl
    have hz : Px.eval (atomV ρ) (zB i) = mul (add one (ρ (xA i))) (add one (ρ (yA i))) := by
      show (portAtom (6 + i)).eval ρ = _
      unfold portAtom
      rw [if_neg (by omega), if_pos (by omega), show 6 + i - 6 = i by omega]
      rfl
    split
    · rw [ho]; ac_rfl
    · rw [hz]; ac_rfl

theorem ports_at (a : Nat) (S : Px) (n : Nat) (hs : toPx (lsub P3NativeRegular.ports .ld a) = S.subst portAtom)
    (hn : (S.subst splitE).nf = (Px.sum ((List.range n).map (pw (List.range 6)))).nf) :
    Ln.run P3NativeRegular.ports ρ a =
      portSum ((List.range 6).map fun i => ρ (xA i)) ((List.range 6).map fun i => ρ (yA i)) n := by
  rw [run_sub_ld, ← eval_px ρ _ (lsub_consts _ .ld (fun _ => rfl) (by decide) a), hs, eval_subst, show (fun i => (portAtom i).eval ρ) = atomV ρ from rfl,
    ← eval_subst_fix (atomV ρ) splitE (splitE_fix ρ) S, px_eq two_F _ _ _ hn, P3PolyNorm.eval_sum, List.map_map]
  exact total_map_congr fun p _ => pw_eval ρ _ (fun i hi => List.mem_range.1 hi) p

/-- **The full ports' agreement** at `0xa00`. -/
theorem ports_full : Ln.run P3NativeRegular.ports ρ 0xa00 =
    portSum ((List.range 6).map fun i => ρ (xA i)) ((List.range 6).map fun i => ρ (yA i)) 42 :=
  ports_at ρ _ _ _ ports_shape.1 full_nf

/-- **All ports' agreement** at `0xa20`. -/
theorem ports_all : Ln.run P3NativeRegular.ports ρ 0xa20 =
    portSum ((List.range 6).map fun i => ρ (xA i)) ((List.range 6).map fun i => ρ (yA i)) 48 :=
  ports_at ρ _ _ _ ports_shape.2 all_nf

end Ports

#assert_std_axioms ports_shape full_nf all_nf ports_full ports_all

/-! ## The cells' agreements -/

def vtA (i : Nat) : Nat := 0x1c00 + 32 * i

/-- The two low round coordinates of the gate point and of the table point. -/
def u2A : List Nat := (List.range 2).map fun i => 0x400 + 32 * (11 + i)
def v2A : List Nat := (List.range 2).map fun i => 0x6c0 + 32 * (11 + i)

/-- The round sums over the 24 rounds: the port agreement of the round's half, times the round
weight of the gate point at `t` and of the table point at `t + k`, each the low pair's weight
times the high three's (`eqs` at `0x1800` and `0x1c00`). -/
def rsS (k : Nat) : Px :=
  Px.sum ((List.range 24).map fun t => .m (.v (if t < 12 then 0xa00 else 0xa20))
    (.m (.m (Px.tab u2A (t % 4)) (.v (utA (t / 4)))) (.m (Px.tab v2A ((t + k) % 4)) (.v (vtA ((t + k) / 4))))))

theorem rounds_nf : (toPx (lsub P3NativeRegular.roundSums .ld 0xa40)).nf = (rsS 0).nf ∧
    (toPx (lsub P3NativeRegular.roundSums .ld 0xa60)).nf = (rsS 1).nf := by
  decide +kernel

theorem map_at (ρ : Nat → F) (base : Nat) (u : List F) (hu : u.length = 22)
    (hx : ∀ i, i < 22 → ρ (base + 32 * i) = u.getD i zero) (o n : Nat) (hon : o + n ≤ 22) :
    ((List.range n).map fun i => ρ (base + 32 * (o + i))) = (u.drop o).take n := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    have hi : i < n := by simpa using h1
    rw [hx _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

/-- The round sums' value: `Σ_t P_t · R_t · R'_{t+k}`. -/
theorem rsS_eval (ρ : Nat → F) (u w : List F) (hu : u.length = 22) (hw : w.length = 22)
    (hx : ∀ i, i < 22 → ρ (0x400 + 32 * i) = u.getD i zero)
    (hy : ∀ i, i < 22 → ρ (0x6c0 + 32 * i) = w.getD i zero)
    (hut : ∀ i, i < 8 → ρ (utA i) = tab ((u.drop 13).take 3) i)
    (hvt : ∀ i, i < 8 → ρ (vtA i) = tab ((w.drop 13).take 3) i) (k : Nat) (hk : k ≤ 1) :
    (rsS k).eval ρ = total ((List.range 24).map fun t => mul (ρ (if t < 12 then 0xa00 else 0xa20))
      (mul (tab ((u.drop 11).take 5) t) (tab ((w.drop 11).take 5) (t + k)))) := by
  rw [rsS, P3PolyNorm.eval_sum, List.map_map]
  apply total_map_congr
  intro t ht
  have ht := List.mem_range.1 ht
  have hU : u2A.map ρ = (u.drop 11).take 2 := by rw [u2A, List.map_map]; exact map_at ρ _ u hu hx 11 2 (by decide)
  have hV : v2A.map ρ = (w.drop 11).take 2 := by rw [v2A, List.map_map]; exact map_at ρ _ w hw hy 11 2 (by decide)
  have l2 : ∀ x : List F, x.length = 22 → ((x.drop 11).take 2).length = 2 := fun x hx => by simp [hx]
  have t5 : ∀ x : List F, (x.drop 11).take 5 = (x.drop 11).take 2 ++ (x.drop 13).take 3 := fun x => by
    rw [show 5 = 2 + 3 from rfl, List.take_add, List.drop_drop]
  show mul (ρ _) (mul (mul ((Px.tab u2A (t % 4)).eval ρ) (ρ (utA (t / 4))))
    (mul ((Px.tab v2A ((t + k) % 4)).eval ρ) (ρ (vtA ((t + k) / 4))))) = _
  rw [eval_tab, eval_tab, hU, hV, hut _ (by omega), hvt _ (by omega), t5, t5, tab_append, tab_append, l2 u hu,
    l2 w hw]

/-- **The cells' agreements**: `roundSums` writes `Σ_c U_c V_c` at `0xa40` and `Σ_c U_c V_{c'}` at
`0xa60` over S03's cells, from the port agreements at `0xa00`, `0xa20`, the two points'
coordinates and the weights of their high round coordinates. -/
theorem roundSums_run (ρ : Nat → F) (u w : List F) (hu : u.length = 22) (hw : w.length = 22)
    (hx : ∀ i, i < 22 → ρ (0x400 + 32 * i) = u.getD i zero)
    (hy : ∀ i, i < 22 → ρ (0x6c0 + 32 * i) = w.getD i zero)
    (hut : ∀ i, i < 8 → ρ (utA i) = tab ((u.drop 13).take 3) i)
    (hvt : ∀ i, i < 8 → ρ (vtA i) = tab ((w.drop 13).take 3) i)
    (hF : ρ 0xa00 = portSum (u.drop 16) (w.drop 16) 42) (hA : ρ 0xa20 = portSum (u.drop 16) (w.drop 16) 48) :
    Ln.run P3NativeRegular.roundSums ρ 0xa40 =
        total (s03Cells.map fun x => mul (tab (u.drop 11) x.1) (tab (w.drop 11) x.1)) ∧
      Ln.run P3NativeRegular.roundSums ρ 0xa60 =
        total (s03Cells.map fun x => mul (tab (u.drop 11) x.1) (tab (w.drop 11) x.2.1)) := by
  have l5 : ∀ x : List F, x.length = 22 → ((x.drop 11).take 5).length = 5 := fun x hx => by simp [hx]
  have sp : ∀ x : List F, x.drop 11 = (x.drop 11).take 5 ++ x.drop 16 := fun x => by
    conv => lhs; rw [← List.take_append_drop 5 (x.drop 11)]
    rw [List.drop_drop]
  have pv : ∀ t, ρ (if t < 12 then 0xa00 else 0xa20) =
      if t < 12 then portSum (u.drop 16) (w.drop 16) 42 else portSum (u.drop 16) (w.drop 16) 48 := fun t => by
    split <;> assumption
  have pair := fun k (hk : k ≤ 1) => s03Cells_pair ((u.drop 11).take 5) (u.drop 16) ((w.drop 11).take 5) (w.drop 16)
    (l5 u hu) (l5 w hw) k hk
  rw [← sp u, ← sp w] at pair
  obtain ⟨n0, n1⟩ := rounds_nf
  refine ⟨?_, ?_⟩
  · have e := pair 0 (by decide)
    simp only [Nat.add_zero] at e
    rw [ln_px ρ _ _ _ n0, rsS_eval ρ u w hu hw hx hy hut hvt 0 (by decide)]
    simp only [Nat.add_zero]
    rw [e]
    exact total_map_congr fun t _ => by rw [pv]
  · rw [ln_px ρ _ _ _ n1, rsS_eval ρ u w hu hw hx hy hut hvt 1 (by decide),
      total_map_congr (l := s03Cells) (g := fun x => mul (tab (u.drop 11) x.1) (tab (w.drop 11) (x.1 + 1)))
        fun x hx => by
          obtain ⟨p, t, _, _, _, rfl⟩ := mem_s03Cells.1 hx
          rfl,
      pair 1 (by decide)]
    exact total_map_congr fun t _ => by rw [pv]

/-! ## The closing word -/

theorem close_nf : (toPx (lsub P3NativeRegular.close .ld 0xc40)).nf =
    (Px.a (.m (.v 0xaa0) (.v 0xa40)) (.m (.v 0xa60) (.m (.v 0x9c0) (.m (.v 0xa80) (.v 0x2c00))))).nf := by
  decide +kernel

/-- **The closing block** leaves `krMatrixClosed` at `0xc40` when its inputs hold the stencil
`krSame` (`0xaa0`), the cells' two agreements (`0xa40`, `0xa60`), `γ²` (`0x9c0`), the lanes'
agreement (`0xa80`) and the identity shift's correlation (`0x2c00`). -/
theorem close_matrix (ρ : Nat → F) (cs : List (Nat × Nat × BitVec 64)) (U V uL uH vL vH : List F) (g : F)
    (hlin : ρ 0xaa0 = krSame U V uL vL g)
    (hsame : ρ 0xa40 = total (cs.map fun x => mul (tab uH x.1) (tab vH x.1)))
    (hnext : ρ 0xa60 = total (cs.map fun x => mul (tab uH x.1) (tab vH x.2.1)))
    (hg : ρ 0x9c0 = mul g g) (hlane : ρ 0xa80 = total ((List.range 25).map fun j => mul (tab uL j) (tab vL j)))
    (hcorr : ρ 0x2c00 = opCorr U V .id) :
    Ln.run P3NativeRegular.close ρ 0xc40 = krMatrixClosed cs U V uL uH vL vH g := by
  rw [ln_px ρ _ _ _ close_nf]
  show add (mul (ρ 0xaa0) (ρ 0xa40)) (mul (ρ 0xa60) (mul (ρ 0x9c0) (mul (ρ 0xa80) (ρ 0x2c00)))) = _
  rw [hlin, hsame, hnext, hg, hlane, hcorr, krMatrixClosed, krNext, mul_comm (krSame U V uL vL g)]
  congr 2
  ac_rfl

/-- The identity shift's correlation is entry 0 of the shift table `shifts` builds. -/
theorem opCorr_id (U V : List F) (hU : U.length = 6) : opCorr U V .id = P3RoundShifts.corrC U V 0 :=
  P3RoundLanes.opCorr_rotOp U V hU 0

#assert_std_axioms rounds_nf roundSums_run close_nf close_matrix opCorr_id

end Dreggference.Evm.P3RegularS03
