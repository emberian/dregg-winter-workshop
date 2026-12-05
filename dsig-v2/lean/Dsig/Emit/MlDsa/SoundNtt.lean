import Dsig.Emit.MlDsa.Ntt
import Dsig.Emit.MlDsa65Descriptor

/-! # The `m` table of `mldsa65_verify`: NTTs and the verification equation

From `Sat mlDsa65Descriptor pub wit`, as congruences mod `q` between the values `memVal` of the
rows of `m` and Algorithm 41 (`ntt_rows`), and the pointwise check of row `r`
(`pointwise_rows`): `NTT(w_r) ≡ Σ_s A_hat[r][s] ∘ NTT(z_s) - NTT(c) ∘ NTT(t1_r 2^d)`.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

abbrev D : CanonicalDescriptor := mlDsa65Descriptor

theorem memRows : 1 <<< memLog = 65536 := rfl

theorem hasMem : HasMem D memLog mlProg where
  find := rfl
  gates := fun _ hg => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hg))))
  pulls := fun _ hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hp))))
  logRows := by decide

theorem shr_le (x : Nat) : 128 >>> x ≤ 128 := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

theorem q_lt : q < 2 ^ 23 := by decide

/-- Discharge `MemRowWf` of a concrete row literal. -/
macro "wf_tac" : tactic => `(tactic| (constructor <;>
  (try dsimp only [zsAddr, cplAddr, cmiAddr, nttAddr, pwAddr, zShift] at *) <;> (try split) <;>
  ((try unfold q at *) <;> omega)))

theorem nttRow_wf (p l j : Nat) (hp : p < 18) (hl : l < 9) (hj : j < 256) :
    MemRowWf 65536 (nttRow p l j) := by
  have hs := shr_le (l - 1)
  have hz := zeta_lt (2 ^ (l - 1) + j / (2 * (128 >>> (l - 1))))
  unfold nttRow
  split
  · split
    · wf_tac
    · split
      · wf_tac
      · split
        · wf_tac
        · wf_tac
  · dsimp only
    generalize 128 >>> (l - 1) = len at *
    generalize zeta (2 ^ (l - 1) + j / (2 * len)) = z at *
    split
    · wf_tac
    · wf_tac

theorem pwRow_wf (r j i : Nat) (hr : r < 6) (hj : j < 256) (hi : i < 7) :
    MemRowWf 65536 (pwRow r j i) := by
  unfold pwRow
  split
  · wf_tac
  · split
    · wf_tac
    · wf_tac

theorem mlProg_wf (a : Nat) (ha : a < 1 <<< memLog) : MemRowWf (1 <<< memLog) (mlProg a) := by
  rw [memRows] at ha ⊢
  unfold mlProg
  split
  · wf_tac
  split
  · wf_tac
  split
  · wf_tac
  split
  · wf_tac
  split
  · wf_tac
  split
  · exact pwRow_wf _ _ _ (by omega) (by omega) (by omega)
  split
  · exact nttRow_wf _ _ _ (by omega) (by omega) (by omega)
  · wf_tac

/-! ## Decoding the program at the circuit's addresses -/

theorem mlProg_ntt (p l j : Nat) (hp : p < 18) (hl : l < 9) (hj : j < 256) :
    mlProg (nttAddr p l j) = nttRow p l j := by
  have h1 : (nttAddr p l j - 16384) / 256 / 9 = p := by unfold nttAddr; omega
  have h2 : (nttAddr p l j - 16384) / 256 % 9 = l := by unfold nttAddr; omega
  have h3 : (nttAddr p l j - 16384) % 256 = j := by unfold nttAddr; omega
  unfold mlProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold nttAddr; omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold nttAddr; omega)), h1, h2, h3]

theorem mlProg_pw (r j i : Nat) (hr : r < 6) (hj : j < 256) (hi : i < 7) :
    mlProg (pwAddr r j i) = pwRow r j i := by
  have h1 : (pwAddr r j i - 4096) / 7 / 256 = r := by unfold pwAddr; omega
  have h2 : (pwAddr r j i - 4096) / 7 % 256 = j := by unfold pwAddr; omega
  have h3 : (pwAddr r j i - 4096) % 7 = i := by unfold pwAddr; omega
  unfold mlProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold pwAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold pwAddr; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold pwAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold pwAddr; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold pwAddr; omega)), ite_eq_left_of_eq_true _ _ (eq_true (by unfold pwAddr; omega)), h1, h2, h3]

theorem mlProg_zx (s j : Nat) (hs : s < 5) (hj : j < 256) :
    mlProg (zxAddr s j) = { op := 1, ex := 1, ax := 3, ay := zsAddr s j, zp := 8 } := by
  unfold mlProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold zxAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold zxAddr; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold zxAddr; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by unfold zxAddr; omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by unfold zxAddr; omega)),
    show zxAddr s j - 1280 = zsAddr s j by unfold zxAddr zsAddr; omega]

/-! ## Row facts -/

section
variable {pub wit : TableAssignment} (hsat : Sat D pub wit)
include hsat

/-- The value of row `a` of `m`. -/
abbrev mv (pub wit : TableAssignment) (a : Nat) : Nat := memVal D pub wit memLog mlProg a

theorem mv_lt (a : Nat) (ha : a < 65536) : mv pub wit a < 2 ^ 23 :=
  memVal_lt hasMem hsat a ha

theorem mv_fixed (a : Nat) (ha : a < 65536) (hfx : (mlProg a).fx = 1) :
    mv pub wit a = (mlProg a).kc :=
  mem_fx hasMem hsat mlProg_wf a ha hfx

theorem mv_zero : mv pub wit 0 = 0 := mv_fixed hsat 0 (by decide) rfl
theorem mv_one : mv pub wit 1 = 1 := mv_fixed hsat 1 (by decide) rfl
theorem mv_two : mv pub wit 2 = 8192 := mv_fixed hsat 2 (by decide) rfl
theorem mv_three : mv pub wit 3 = 3144 := mv_fixed hsat 3 (by decide) rfl

/-- A computed row, reduced mod `q`. -/
theorem mv_op (a : Nat) (ha : a < 65536) (hop : (mlProg a).op = 1)
    (hpub : (mlProg a).sa = 1 → memPub pub a < 2 ^ 23) :
    mv pub wit a % q = (mv pub wit (mlProg a).ax + ((mlProg a).zp + (mlProg a).sa * memPub pub a +
      (mlProg a).sc * mv pub wit (mlProg a).au) * mv pub wit (mlProg a).ay) % q := by
  obtain ⟨k, _, _, h⟩ := mem_op hasMem hsat mlProg_wf a ha hop hpub
  rw [← h, Nat.add_mul_mod_self_left]

/-! ## The NTT layers -/

/-- Every layer of every NTT the circuit computes is Algorithm 41 on its layer-0 row values,
    mod `q`. -/
theorem ntt_rows (p : Nat) (hp : p < 18) : ∀ l, l ≤ 8 → ∀ j, j < 256 →
    mv pub wit (nttAddr p l j) % q =
      (nttUpTo l (tab fun i => mv pub wit (nttAddr p 0 i))).getD j 0 % q
  | 0, _, j, hj => by simp only [nttUpTo]; rw [tab_getD _ hj]
  | l + 1, hl, j, hj => by
    have ih := ntt_rows p hp l (by omega)
    have ha : nttAddr p (l + 1) j < 65536 := by unfold nttAddr; omega
    have hprog := mlProg_ntt p (l + 1) j hp (by omega) hj
    simp only [nttUpTo, nttLayer]
    rw [tab_getD _ hj, ← nttStep_congr l (by omega) (fun i => mv pub wit (nttAddr p l i)) _
      ih j hj]
    have hz := zeta_lt (2 ^ l + j / (2 * (128 >>> l)))
    by_cases hr : j % (2 * (128 >>> l)) < 128 >>> l
    · have hrow : mlProg (nttAddr p (l + 1) j) =
          { op := 1, ax := nttAddr p l j, ay := nttAddr p l (j + (128 >>> l)),
            zp := zeta (2 ^ l + j / (2 * (128 >>> l))) } := by
        rw [hprog]; simp only [nttRow, Nat.add_sub_cancel, Nat.add_one_ne_zero, hr, ite_false,
          ite_true]
      rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h), hrow,
        nttStep_lo _ _ _ hr]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
    · have hrow : mlProg (nttAddr p (l + 1) j) =
          { op := 1, ax := nttAddr p l (j - (128 >>> l)), ay := nttAddr p l j,
            zp := q - zeta (2 ^ l + j / (2 * (128 >>> l))) } := by
        rw [hprog]; simp only [nttRow, Nat.add_sub_cancel, Nat.add_one_ne_zero, hr, ite_false]
      rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h), hrow,
        nttStep_hi _ _ _ hr]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
      exact sub_mul_mod (mv pub wit (nttAddr p l (j - (128 >>> l)))) (mv pub wit (nttAddr p l j))
        _ (Nat.le_of_lt hz)

omit hsat in
theorem mulmod_congr {a a' b b' : Nat} (ha : a % q = a' % q) (hb : b % q = b' % q) :
    a * b % q = a' * b' % q := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-! ## Layer-0 rows -/

/-- `z_s[j] = [zs] - (gamma1 - beta - 1)`, the centered coefficient the prover committed. -/
def zOf (pub wit : TableAssignment) (s j : Nat) : Int :=
  (mv pub wit (zsAddr s j) : Int) - ((gamma1 - beta - 1 : Nat) : Int)

theorem layer0_z (s j : Nat) (hs : s < 5) (hj : j < 256) :
    mv pub wit (nttAddr s 0 j) % q = zModQ (zOf pub wit s j) := by
  have hrow : mlProg (nttAddr s 0 j) = { op := 1, ax := zsAddr s j, ay := 1, zp := zShift } := by
    rw [mlProg_ntt s 0 j (by omega) (by omega) hj]; simp [nttRow, hs]
  have ha : nttAddr s 0 j < 65536 := by unfold nttAddr; omega
  rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h), hrow]
  simp only [Nat.zero_mul, Nat.add_zero]
  rw [mv_one hsat]
  unfold zModQ zOf
  have := mv_lt hsat (zsAddr s j) (by unfold zsAddr; omega)
  generalize mv pub wit (zsAddr s j) = v at *
  unfold q zShift gamma1 beta; omega

/-- **The norm bound, exactly**: `|z_s[j]| < gamma1 - beta`. The exact row `8 [zs] + 3144` is a
    23-bit number iff `[zs] ≤ 2 (gamma1 - beta - 1)`. -/
theorem z_bound (s j : Nat) (hs : s < 5) (hj : j < 256) :
    -((gamma1 - beta : Nat) : Int) < zOf pub wit s j ∧ zOf pub wit s j < ((gamma1 - beta : Nat) : Int) := by
  have ha : zxAddr s j < 65536 := by unfold zxAddr; omega
  have hp := mlProg_zx s j hs hj
  obtain ⟨k, _, hk0, h⟩ := mem_op hasMem hsat mlProg_wf (zxAddr s j) ha (by rw [hp])
    (by rw [hp]; intro h; cases h)
  rw [hp] at h hk0
  have hk : k = 0 := hk0 rfl
  subst hk
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul] at h
  change mv pub wit (zxAddr s j) = mv pub wit 3 + 8 * mv pub wit (zsAddr s j) at h
  rw [mv_three hsat] at h
  have hlt := mv_lt hsat (zxAddr s j) ha
  unfold zOf
  unfold gamma1 beta
  omega

theorem layer0_c (j : Nat) (hj : j < 256) :
    mv pub wit (nttAddr 5 0 j) % q =
      (mv pub wit (cplAddr j) + (q - 1) * mv pub wit (cmiAddr j)) % q := by
  have hrow : mlProg (nttAddr 5 0 j) =
      { op := 1, ax := cplAddr j, ay := cmiAddr j, zp := q - 1 } := by
    rw [mlProg_ntt 5 0 j (by omega) (by omega) hj]; simp [nttRow]
  have ha : nttAddr 5 0 j < 65536 := by unfold nttAddr; omega
  rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h), hrow]
  simp only [Nat.zero_mul, Nat.add_zero]

theorem layer0_t (r j : Nat) (hr : r < 6) (hj : j < 256)
    (hpub : memPub pub (nttAddr (6 + r) 0 j) < 2 ^ 23) :
    mv pub wit (nttAddr (6 + r) 0 j) % q = memPub pub (nttAddr (6 + r) 0 j) * 2 ^ dBits % q := by
  have hrow : mlProg (nttAddr (6 + r) 0 j) = { op := 1, ax := 0, ay := 2, sa := 1 } := by
    rw [mlProg_ntt (6 + r) 0 j (by omega) (by omega) hj]
    simp [nttRow, show ¬ 6 + r < 5 by omega, show ¬ 6 + r = 5 by omega, show 6 + r < 12 by omega]
  have ha : nttAddr (6 + r) 0 j < 65536 := by unfold nttAddr; omega
  rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro _; exact hpub), hrow]
  simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [mv_zero hsat, mv_two hsat, Nat.zero_add]
  rfl

/-! ## The pointwise rows -/

/-- Row `r`, coefficient `j`: `Σ_s A[r][s][j] · NTT(z_s)[j] ≡ NTT(w_r)[j] + NTT(c)[j] · NTT(t_r)[j]`,
    with `A` the public multipliers of the rows `pwAddr r j s`. -/
theorem pointwise_rows (r j : Nat) (hr : r < 6) (hj : j < 256)
    (hpub : ∀ s, s < 5 → memPub pub (pwAddr r j s) < 2 ^ 23) :
    (memPub pub (pwAddr r j 0) * mv pub wit (nttAddr 0 8 j) +
      memPub pub (pwAddr r j 1) * mv pub wit (nttAddr 1 8 j) +
      memPub pub (pwAddr r j 2) * mv pub wit (nttAddr 2 8 j) +
      memPub pub (pwAddr r j 3) * mv pub wit (nttAddr 3 8 j) +
      memPub pub (pwAddr r j 4) * mv pub wit (nttAddr 4 8 j)) % q =
    (mv pub wit (nttAddr (12 + r) 8 j) +
      mv pub wit (nttAddr 5 8 j) * mv pub wit (nttAddr (6 + r) 8 j)) % q := by
  have hacc : ∀ i, i < 5 → mv pub wit (pwAddr r j i) % q =
      ((if i = 0 then 0 else mv pub wit (pwAddr r j (i - 1))) +
        memPub pub (pwAddr r j i) * mv pub wit (nttAddr i 8 j)) % q := by
    intro i hi
    have ha : pwAddr r j i < 65536 := by unfold pwAddr; omega
    have hrow : mlProg (pwAddr r j i) =
        { op := 1, sa := 1, ax := if i = 0 then 0 else pwAddr r j (i - 1), ay := nttAddr i 8 j } := by
      rw [mlProg_pw r j i hr hj (by omega)]; simp [pwRow, hi]
    rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro _; exact hpub i hi), hrow]
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    by_cases h0 : i = 0
    · simp only [h0, ite_true, mv_zero hsat]
    · simp only [h0, ite_false]
  have h5 : mv pub wit (pwAddr r j 5) % q = (mv pub wit (nttAddr (12 + r) 8 j) +
      mv pub wit (nttAddr 5 8 j) * mv pub wit (nttAddr (6 + r) 8 j)) % q := by
    have ha : pwAddr r j 5 < 65536 := by unfold pwAddr; omega
    have hrow : mlProg (pwAddr r j 5) =
        { op := 1, sc := 1, ax := nttAddr (12 + r) 8 j, au := nttAddr 5 8 j,
          ay := nttAddr (6 + r) 8 j } := by
      rw [mlProg_pw r j 5 hr hj (by omega)]; simp [pwRow]
    rw [mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h), hrow]
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have h6 : (mv pub wit (pwAddr r j 4) + (q - 1) * mv pub wit (pwAddr r j 5)) % q = 0 := by
    have ha : pwAddr r j 6 < 65536 := by unfold pwAddr; omega
    have hrow : mlProg (pwAddr r j 6) =
        { op := 1, zr := 1, ax := pwAddr r j 4, ay := pwAddr r j 5, zp := q - 1 } := by
      rw [mlProg_pw r j 6 hr hj (by omega)]; simp [pwRow]
    have hz := mem_zr hasMem hsat (pwAddr r j 6) ha (by rw [hrow])
    have := mv_op hsat _ ha (by rw [hrow]) (by rw [hrow]; intro h; cases h)
    rw [hrow] at this
    simp only [Nat.zero_mul, Nat.add_zero] at this
    change mv pub wit (pwAddr r j 6) = 0 at hz
    rw [← this, hz, Nat.zero_mod]
  have e0 := hacc 0 (by decide)
  have e1 := hacc 1 (by decide)
  have e2 := hacc 2 (by decide)
  have e3 := hacc 3 (by decide)
  have e4 := hacc 4 (by decide)
  simp only [ite_true, Nat.zero_add, show ¬ (1 = 0) from by decide, show ¬ (2 = 0) from by decide,
    show ¬ (3 = 0) from by decide, show ¬ (4 = 0) from by decide, ite_false, Nat.reduceSub] at e0 e1 e2 e3 e4
  rw [← h5]
  generalize memPub pub (pwAddr r j 0) * mv pub wit (nttAddr 0 8 j) = P0 at *
  generalize memPub pub (pwAddr r j 1) * mv pub wit (nttAddr 1 8 j) = P1 at *
  generalize memPub pub (pwAddr r j 2) * mv pub wit (nttAddr 2 8 j) = P2 at *
  generalize memPub pub (pwAddr r j 3) * mv pub wit (nttAddr 3 8 j) = P3 at *
  generalize memPub pub (pwAddr r j 4) * mv pub wit (nttAddr 4 8 j) = P4 at *
  unfold q at *
  omega

/-! ## `w'_approx` -/

omit hsat in
theorem getD_map_range {α : Type} (n : Nat) (g : Nat → α) (d : α) (s : Nat) (hs : s < n) :
    ((Array.range n).map g).getD s d = g s := by
  simp [Array.getD, hs]

omit hsat in
theorem sumRange_five (f : Nat → Nat) : sumRange lCols f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [sumRange, lCols, List.range, List.range.loop]

/-- The transformed operand `p` of the circuit is Algorithm 41 of any polynomial congruent to its
    layer-0 rows. -/
theorem ntt_operand (p : Nat) (hp : p < 18) (a : Poly)
    (ha : ∀ x, x < 256 → mv pub wit (nttAddr p 0 x) % q = a.getD x 0 % q) (j : Nat) (hj : j < 256) :
    (ntt a).getD j 0 % q = mv pub wit (nttAddr p 8 j) % q := by
  rw [ntt_rows hsat p hp 8 (Nat.le_refl _) j hj]
  exact nttUpTo_congr _ _ (fun x hx => by rw [tab_getD _ hx]; exact (ha x hx).symm) 8
    (Nat.le_refl _) j hj

/-- **The verification equation.** If the public multipliers of row `r` are `A_hat[r]` and
    `t1_r`, the layer-0 rows of operands `0..5` are congruent to `z` and `c`, and the layer-0 rows
    of operand `12 + r` are canonical, then those rows are
    `NTT^{-1}(A_hat ∘ NTT(z) - NTT(c) ∘ NTT(t1 · 2^d))_r`. -/
theorem w_eq_wApprox (aHat : Nat → Nat → Nat → Nat) (t1 : Nat → Nat → Nat) (c : Poly)
    (z : Nat → Nat → Int) (r : Nat) (hr : r < 6)
    (hA : ∀ s, s < 5 → ∀ j, j < 256 → memPub pub (pwAddr r j s) = aHat r s j)
    (hAq : ∀ s, s < 5 → ∀ j, j < 256 → aHat r s j < 2 ^ 23)
    (hT : ∀ j, j < 256 → memPub pub (nttAddr (6 + r) 0 j) = t1 r j)
    (hTq : ∀ j, j < 256 → t1 r j < 2 ^ 23)
    (hc : ∀ x, x < 256 → mv pub wit (nttAddr 5 0 x) % q = c.getD x 0 % q)
    (hz : ∀ s, s < 5 → ∀ x, x < 256 → mv pub wit (nttAddr s 0 x) % q = zModQ (z s x))
    (hw : ∀ j, j < 256 → mv pub wit (nttAddr (12 + r) 0 j) < q) (j : Nat) (hj : j < 256) :
    mv pub wit (nttAddr (12 + r) 0 j) = (wApprox aHat t1 c z r).getD j 0 := by
  refine (tab_getD (fun i => mv pub wit (nttAddr (12 + r) 0 i)) hj).symm.trans ?_
  unfold wApprox
  dsimp only
  refine ntt_eq_imp _ _ (fun i hi => by rw [tab_getD _ hi]; exact hw i hi) (fun i hi => ?_) j hj
  rw [ntt_operand hsat (12 + r) (by omega) _ (fun x hx => by rw [tab_getD _ hx]) i hi, tab_getD _ hi]
  unfold wHatCoeff
  rw [sumRange_five]
  simp only [getD_map_range lCols _ _ _ (show 0 < lCols by decide),
    getD_map_range lCols _ _ _ (show 1 < lCols by decide),
    getD_map_range lCols _ _ _ (show 2 < lCols by decide),
    getD_map_range lCols _ _ _ (show 3 < lCols by decide),
    getD_map_range lCols _ _ _ (show 4 < lCols by decide)]
  have hZ : ∀ s, s < 5 → (ntt (tab fun x => zModQ (z s x))).getD i 0 % q =
      mv pub wit (nttAddr s 8 i) % q := fun s hs =>
    ntt_operand hsat s (by omega) _ (fun x hx => by
      rw [tab_getD _ hx, hz s hs x hx]
      unfold zModQ; generalize z s x = v; unfold q; omega) i hi
  have hC : (ntt c).getD i 0 % q = mv pub wit (nttAddr 5 8 i) % q :=
    ntt_operand hsat 5 (by omega) _ hc i hi
  have hTt : (ntt (tab fun x => t1 r x * 2 ^ dBits % q)).getD i 0 % q =
      mv pub wit (nttAddr (6 + r) 8 i) % q :=
    ntt_operand hsat (6 + r) (by omega) _ (fun x hx => by
      rw [tab_getD _ hx, layer0_t hsat r x hr hx (by rw [hT x hx]; exact hTq x hx), hT x hx,
        Nat.mod_mod]) i hi
  have hpw := pointwise_rows hsat r i hr hi (fun s hs => by rw [hA s hs i hi]; exact hAq s hs i hi)
  rw [hA 0 (by decide) i hi, hA 1 (by decide) i hi, hA 2 (by decide) i hi, hA 3 (by decide) i hi,
    hA 4 (by decide) i hi] at hpw
  have m0 := mulmod_congr (a := aHat r 0 i) rfl (hZ 0 (by decide))
  have m1 := mulmod_congr (a := aHat r 1 i) rfl (hZ 1 (by decide))
  have m2 := mulmod_congr (a := aHat r 2 i) rfl (hZ 2 (by decide))
  have m3 := mulmod_congr (a := aHat r 3 i) rfl (hZ 3 (by decide))
  have m4 := mulmod_congr (a := aHat r 4 i) rfl (hZ 4 (by decide))
  have mct := mulmod_congr hC hTt
  generalize aHat r 0 i * (ntt (tab fun x => zModQ (z 0 x))).getD i 0 = Q0 at *
  generalize aHat r 1 i * (ntt (tab fun x => zModQ (z 1 x))).getD i 0 = Q1 at *
  generalize aHat r 2 i * (ntt (tab fun x => zModQ (z 2 x))).getD i 0 = Q2 at *
  generalize aHat r 3 i * (ntt (tab fun x => zModQ (z 3 x))).getD i 0 = Q3 at *
  generalize aHat r 4 i * (ntt (tab fun x => zModQ (z 4 x))).getD i 0 = Q4 at *
  generalize (ntt c).getD i 0 * (ntt (tab fun x => t1 r x * 2 ^ dBits % q)).getD i 0 = CT' at *
  generalize aHat r 0 i * mv pub wit (nttAddr 0 8 i) = P0 at *
  generalize aHat r 1 i * mv pub wit (nttAddr 1 8 i) = P1 at *
  generalize aHat r 2 i * mv pub wit (nttAddr 2 8 i) = P2 at *
  generalize aHat r 3 i * mv pub wit (nttAddr 3 8 i) = P3 at *
  generalize aHat r 4 i * mv pub wit (nttAddr 4 8 i) = P4 at *
  generalize mv pub wit (nttAddr 5 8 i) * mv pub wit (nttAddr (6 + r) 8 i) = CT at *
  unfold q at *
  omega

end

end Dsig.Emit.MlDsa
