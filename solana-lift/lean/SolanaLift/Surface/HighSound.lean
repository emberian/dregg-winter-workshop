-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.WideSound

/-!
# The schoolbook division
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

attribute [local irreducible] ext Opd.val

theorem set_same {l : List Nat} {i z : Nat} (h : l[i]? = some z) : l.set i z = l := by
  apply List.ext_getElem?
  intro j
  by_cases c : i = j
  · subst c; rw [h, List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]
  · rw [List.getElem?_set_ne c]

theorem len_of {l : List Nat} {i z : Nat} (h : l[i]? = some z) : i < l.length := (List.getElem?_eq_some_iff.mp h).1

section
variable {S : Runtime} {N : Nat} {D : List Den} {m : GuestMem} {e : Env} {c : Cond} {t f : T}
theorem run_join {b k : T} : (T.join b k).run S N D e m = k.run S N (b.run S N D :: D) e m := rfl
theorem run_t (h : c.val e = true) : (T.ite c t f).run S N D e m = t.run S N D e m := by simp only [T.run, h, ite_true]
theorem run_f (h : ¬ c.val e = true) : (T.ite c t f).run S N D e m = f.run S N D e m := by
  simp only [Bool.not_eq_true] at h; simp only [T.run, h, Bool.false_eq_true, ite_false]
end

theorem cv {e : Env} {op : JmpCond} {a b : Opd} {x y : UInt64} (ha : a.val e = x) (hb : b.val e = y) : Cond.val e ⟨op, a, b⟩ = evalJcc64 op x y := by
  simp only [Cond.val, ha, hb]

/-- **The correction of a digit** leaves the right digit `Q`, and the remainder `R` on top of what is to be subtracted. -/
theorem fix_ok {S : Runtime} {N : Nat} {D : List Den} {m : GuestMem} {e : Env} {n : Nat} {l : List Nat} {ih it iq iE H Y q E Q R : Nat}
    (h1 : l[ih]? = some H) (h2 : l[it]? = some Y) (h3 : l[iq]? = some q) (h4 : l[iE]? = some E)
    (n1 : iq ≠ ih) (n2 : iq ≠ it) (n3 : iE ≠ iq) (n4 : iE ≠ ih) (n5 : it ≠ ih)
    (bH : H < 2 ^ 64) (bT : Y < 2 ^ 64) (bE : E < 2 ^ 64) (bE' : 2 ^ 63 ≤ E) (hHE : H < E)
    (c1 : Y ≤ H → Q = q ∧ R = H - Y)
    (c2 : H < Y → 1 ≤ q ∧ (Y ≤ H + E → Q = q - 1 ∧ R = H + E - Y) ∧ (H + E < Y → 2 ≤ q ∧ Q = q - 2 ∧ R = H + E + E - Y)) :
    (fixDigit (n + ih) (n + it) (n + iq) (n + iE)).run S N D (ext e n l) m =
      (D.getD 0 fun _ _ => .fail) (ext e n ((l.set iq Q).set ih (Y + R))) m := by
  have li := len_of h1; have lq := len_of h3
  unfold fixDigit
  simp only [T.seq, List.foldr_cons, List.foldr_nil]
  have c0 := cv (op := .ge) (ext_at (e := e) (n := n) h1) (ext_at (e := e) (n := n) h2)
  by_cases a : Y ≤ H
  · rw [run_t (by rw [c0, ge_iff bH bT]; exact a)]
    obtain ⟨rfl, rfl⟩ := c1 a
    rw [set_same h3, show Y + (H - Y) = H by omega, set_same h1]; rfl
  · rw [run_f (by rw [c0, ge_iff bH bT]; exact a)]
    obtain ⟨q1, d1, d2⟩ := c2 (by omega)
    -- one less, and the denominator back
    have s1 := goPut (S := S) (N := N) (D := D) (m := m) (e := e) (n := n) (l := l) (i := iq) (op := .sub) (a := .v (n + iq)) (b := c64 1) (z := q - 1)
      (k := T.ins (.bin (n + ih) .add (.v (n + ih)) (.v (n + iE)))
        (.ite ⟨.lt, .v (n + ih), .v (n + iE)⟩ (.jmp 0) (.ite ⟨.ge, .v (n + ih), .v (n + it)⟩ (.jmp 0)
          (.ins (.bin (n + iq) .sub (.v (n + iq)) (c64 1)) (.ins (.bin (n + ih) .add (.v (n + ih)) (.v (n + iE))) (.jmp 0))))))
      (ext_at h3) (k_val 1 _) (subE q1) lq
    have g1 : (l.set iq (q - 1))[ih]? = some H := by rw [List.getElem?_set_ne n1]; exact h1
    have g2 : (l.set iq (q - 1))[iE]? = some E := by rw [List.getElem?_set_ne (Ne.symm n3)]; exact h4
    have s2 := goPut (S := S) (N := N) (D := D) (m := m) (e := e) (n := n) (l := l.set iq (q - 1)) (i := ih) (op := .add) (a := .v (n + ih)) (b := .v (n + iE)) (z := H + E)
      (k := T.ite ⟨.lt, .v (n + ih), .v (n + iE)⟩ (.jmp 0) (.ite ⟨.ge, .v (n + ih), .v (n + it)⟩ (.jmp 0)
          (.ins (.bin (n + iq) .sub (.v (n + iq)) (c64 1)) (.ins (.bin (n + ih) .add (.v (n + ih)) (.v (n + iE))) (.jmp 0)))))
      (ext_at g1) (ext_at g2) (addE _ _) (by simpa using li)
    rw [s1, s2]
    have li' : ih < (l.set iq (q - 1)).length := by simpa using li
    have k1 : ((l.set iq (q - 1)).set ih (H + E))[ih]? = some (H + E) := List.getElem?_set_self li'
    have k2 : ((l.set iq (q - 1)).set ih (H + E))[iE]? = some E := by rw [List.getElem?_set_ne (Ne.symm n4)]; exact g2
    have k3 : ((l.set iq (q - 1)).set ih (H + E))[it]? = some Y := by
      rw [List.getElem?_set_ne (Ne.symm n5), List.getElem?_set_ne n2]; exact h2
    have k4 : ((l.set iq (q - 1)).set ih (H + E))[iq]? = some (q - 1) := by
      rw [List.getElem?_set_ne (Ne.symm n1), List.getElem?_set_self lq]
    have c1 := cv (op := .lt) (ext_at (e := e) (n := n) k1) (ext_at (e := e) (n := n) k2)
    have c2 := cv (op := .ge) (ext_at (e := e) (n := n) k1) (ext_at (e := e) (n := n) k3)
    by_cases o : 2 ^ 64 ≤ H + E
    · -- the sum is no word: it is large enough
      have : (evalJcc64 .lt (w (H + E)) (w E) = true) := by
        rw [show w (H + E) = w (H + E - 2 ^ 64) from w_eq (by omega), lt_iff (by omega) bE]; omega
      rw [run_t (by rw [c1]; exact this)]
      obtain ⟨rfl, rfl⟩ := d1 (by omega)
      rw [show Y + (H + E - Y) = H + E by omega]; rfl
    · have : ¬ (evalJcc64 .lt (w (H + E)) (w E) = true) := by rw [lt_iff (by omega) bE]; omega
      rw [run_f (by rw [c1]; exact this)]
      by_cases a2 : Y ≤ H + E
      · rw [run_t (by rw [c2, ge_iff (by omega) bT]; exact a2)]
        obtain ⟨rfl, rfl⟩ := d1 a2
        rw [show Y + (H + E - Y) = H + E by omega]; rfl
      · rw [run_f (by rw [c2, ge_iff (by omega) bT]; exact a2)]
        obtain ⟨q2, rfl, rfl⟩ := d2 (by omega)
        have t1 := goPut (S := S) (N := N) (D := D) (m := m) (e := e) (n := n) (i := iq) (op := .sub) (a := .v (n + iq)) (b := c64 1) (z := q - 1 - 1)
          (k := T.ins (.bin (n + ih) .add (.v (n + ih)) (.v (n + iE))) (.jmp 0)) (ext_at k4) (k_val 1 _) (subE (by omega)) (len_of k4)
        have r1 : (((l.set iq (q - 1)).set ih (H + E)).set iq (q - 1 - 1))[ih]? = some (H + E) := by rw [List.getElem?_set_ne n1]; exact k1
        have r2 : (((l.set iq (q - 1)).set ih (H + E)).set iq (q - 1 - 1))[iE]? = some E := by rw [List.getElem?_set_ne (Ne.symm n3)]; exact k2
        have t2 := goPut (S := S) (N := N) (D := D) (m := m) (e := e) (n := n) (i := ih) (op := .add) (a := .v (n + ih)) (b := .v (n + iE)) (z := H + E + E)
          (k := .jmp 0) (ext_at r1) (ext_at r2) (addE _ _) (len_of r1)
        rw [t1, t2, List.set_comm _ _ (Ne.symm n1), List.set_set, List.set_set, show Y + (H + E + E - Y) = H + E + E by omega,
          show q - 1 - 1 = q - 2 by omega]
        rfl

section
variable {S : Runtime} {N : Nat} {m : GuestMem} {e : Env} {n : Nat} {a b d : Opd} {a' b' d' : Nat} (ha : Out e n a a') (hb : Out e n b b') (hd : Out e n d d')
  (lb : b' < 2 ^ 64) (ld' : d' < 2 ^ 64) (le : a' ≤ d') (h0 : 0 < d')
include ha hb hd lb ld' le h0

set_option maxHeartbeats 1000000 in
theorem wideHigh_ok (r : Round) (x : Var) : Ends S N (wideHigh n r x a b d) n x e m (w (quot r a' b' d')) := by
  obtain ⟨M, hM⟩ : ∃ z, z = (2 ^ 64 - 1) / d' := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ z, z = M * d' := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ z, z = M * a' := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ z, z = A * b' := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ z, z = P % 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ z, z = A % 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ z, z = A / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ z, z = b' % 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z, z = A0 * B0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ y, y = z0 / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ z, z = B0 * A1 := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ y, y = z + y1 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ z, z = b' / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ z, z = A0 * B1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ z, z = (z1 + y2) % 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ z, z = A1 * B1 := ⟨_, rfl⟩
  -- the scaled denominator
  have dm : E + (2 ^ 64 - 1) % d' = 2 ^ 64 - 1 := by rw [hE, hM, Nat.mul_comm]; exact Nat.div_add_mod _ _
  have ml := Nat.mod_lt (2 ^ 64 - 1) h0
  have M0 : 0 < M := by rw [hM]; exact Nat.div_pos (by omega) h0
  have dE : d' ≤ E := by rw [hE]; exact Nat.le_mul_of_pos_left _ M0
  have E1 : E < 2 ^ 64 := by omega
  have E2 : 2 ^ 63 ≤ E := by omega
  have AE : A ≤ E := by rw [hA, hE]; exact Nat.mul_le_mul_left _ le
  have A2 : A < 2 ^ 64 := by omega
  have a0 : A0 < 2 ^ 32 := by omega
  have a1 : A1 < 2 ^ 32 := by omega
  have b0 : B0 < 2 ^ 32 := by omega
  have b1 : B1 < 2 ^ 32 := by omega
  have small : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := fun x y hx hy => Nat.mul_le_mul (by omega) (by omega)
  have z0' : z0 < 2 ^ 64 := by have := small _ _ a0 b0; omega
  have y1' := small _ _ b0 a1
  have y2' := small _ _ a0 b1
  have hi' := small _ _ a1 b1
  rw [← hy1] at y1'; rw [← hy2] at y2'; rw [← hhi] at hi'
  have z1' : z1 < 2 ^ 64 := by omega
  -- the upper word of the product
  have up : P / 2 ^ 64 = hi + (z1 + y2) / 2 ^ 32 := by
    have := Quotient.upper (A := A) (b := b')
    simp only [← hP, ← hA0, ← hA1, ← hB0, ← hB1, ← hz0, ← hz, ← hy1, ← hz1, ← hy2, ← hhi] at this
    exact this
  have PE : P < E * 2 ^ 64 := by
    calc P ≤ E * b' := by rw [hP]; exact Nat.mul_le_mul_right _ AE
      _ < E * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left lb (by omega)
  obtain ⟨u, hu⟩ : ∃ z, z = P / 2 ^ 64 := ⟨_, rfl⟩
  have uE : u < E := by rw [hu]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact PE)
  obtain ⟨s, hs⟩ : ∃ z, z = E / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ z, z = E % 2 ^ 32 := ⟨_, rfl⟩
  have eE : s * 2 ^ 32 + E0 = E := by omega
  have s1 : 2 ^ 31 ≤ s := by omega
  have s2 : s < 2 ^ 32 := by omega
  have s3 : E0 < 2 ^ 32 := by omega
  obtain ⟨w1, hw1⟩ : ∃ z, z = lo / 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ z, z = lo % 2 ^ 32 := ⟨_, rfl⟩
  have w1' : w1 < 2 ^ 32 := by omega
  have w0' : w0 < 2 ^ 32 := by omega
  -- the first digit
  obtain ⟨q, hq⟩ : ∃ z, z = u / s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ z, z = u % s := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ z, z = c * 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ z, z = c' + w1 := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ z, z = q * E0 := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ z, z = u * 2 ^ 32 + w1 := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ z, z = N1 / E := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ z, z = N1 % E := ⟨_, rfl⟩
  have d1 := Quotient.digit s1 s2 s3 (r := u) (by rw [eE]; exact uE) w1'
  simp only [eE, ← hq, ← hc, ← hc', ← hH, ← hT1, ← hN1, ← hQ1, ← hR1] at d1
  obtain ⟨d1a, d1b, d1c, d1d, d1e⟩ := d1
  have R1E : R1 < E := by rw [hR1]; exact Nat.mod_lt _ (by omega)
  -- the second
  obtain ⟨p, hp⟩ : ∃ z, z = R1 / s := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = R1 % s := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ z, z = g * 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ z, z = g' + w0 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ z, z = p * E0 := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ z, z = R1 * 2 ^ 32 + w0 := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ z, z = N2 / E := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ z, z = N2 % E := ⟨_, rfl⟩
  have d2 := Quotient.digit s1 s2 s3 (r := R1) (by rw [eE]; exact R1E) w0'
  simp only [eE, ← hp, ← hg, ← hg', ← hG, ← hT2, ← hN2, ← hQ2, ← hR2] at d2
  obtain ⟨d2a, d2b, d2c, d2d, d2e⟩ := d2
  have R2E : R2 < E := by rw [hR2]; exact Nat.mod_lt _ (by omega)
  -- the quotient
  have whole : P / E = Q1 * 2 ^ 32 + Q2 ∧ P % E = R2 := by
    have := Quotient.two (P := P) (D := E) (by omega)
    simp only at this
    rw [show P / 2 ^ 32 % 2 ^ 32 = w1 by omega, show P % 2 ^ 32 = w0 by omega, ← hu, ← hN1, ← hQ1, ← hR1, ← hN2, ← hQ2, ← hR2] at this
    exact this
  have eP : P = M * (a' * b') := by rw [hP, hA, Nat.mul_assoc]
  have sc := Quotient.scale (P := a' * b') (d := d') M0
  rw [← eP, ← hE] at sc
  have down_ : a' * b' / d' = Q1 * 2 ^ 32 + Q2 := by rw [← sc.1]; exact whole.1
  have rem_ : a' * b' % d' = 0 ↔ R2 = 0 := by rw [← sc.2, whole.2]
  -- the run
  suffices ∀ hh, hh + t / 2 ^ 32 = u → ∃ L, ∀ D, (highFirst n r x).run S N D (ext e n [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi, hh]) m =
      (T.jmp 0).run S N D ((ext e n L).set x (w (quot r a' b' d'))) m by
    have start : ∀ D, (wideHigh n r x a b d).run S N D e m = (T.join (highFirst n r x)
        (.ite ⟨.ge, .v (n + 14), .v (n + 13)⟩ (.ins (.mov (n + 16) (.v (n + 15))) (.jmp 0)) (.ins (.bin (n + 16) .add (.v (n + 15)) (c64 (2 ^ 32))) (.jmp 0)))).run
          S N D (ext e n [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi]) m := by
      intro D
      conv => lhs; rw [← ext_nil e n]
      unfold wideHigh
      simp only [T.seq, List.foldr_cons, List.foldr_nil]
      refine Eq.trans (goMov (k_val _ _) rfl) ?_
      simp only [List.cons_append, List.nil_append]
      step nm hM (divE (by decide) ld' h0)
      step nm hE (mulE _ _)
      step nm hA (mulE _ _)
      step nm (hlo.trans (by rw [hP])) (mulM _ _)
      step nm hA0 (loE _ A2)
      step nm hA1 (rshE 32 A2 (by decide))
      step nm hB0 (loE _ lb)
      step nm hz0 (mulE _ _)
      step nm hz (rshE 32 z0' (by decide))
      step nm hy1 (mulE _ _)
      step nm hz1 (addE _ _)
      step nm hB1 (rshE 32 lb (by decide))
      step nm hy2 (mulE _ _)
      step nm ht (addM _ _)
      step nm hhi (mulE _ _)
    by_cases cy : y2 ≤ t
    · obtain ⟨L, hL⟩ := this hi (by omega)
      apply ends_set (l := L)
      intro D
      rw [start D, run_join, run_t (by rw [cv (ext_at (i := 14) rfl) (ext_at (i := 13) rfl), ge_iff (by omega) (by omega)]; exact cy)]
      have := goMov (S := S) (N := N) (D := (highFirst n r x).run S N D :: D) (m := m) (e := e) (n := n)
        (l := [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi]) (i := 16) (a := .v (n + 15)) (x := hi) (k := .jmp 0) (ext_at rfl) rfl
      rw [this]
      exact hL D
    · obtain ⟨L, hL⟩ := this (hi + 2 ^ 32) (by omega)
      apply ends_set (l := L)
      intro D
      rw [start D, run_join, run_f (by rw [cv (ext_at (i := 14) rfl) (ext_at (i := 13) rfl), ge_iff (by omega) (by omega)]; exact cy)]
      have := go (S := S) (N := N) (D := (highFirst n r x).run S N D :: D) (m := m) (e := e) (n := n)
        (l := [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi]) (i := 16) (op := .add) (a := .v (n + 15)) (b := c64 (2 ^ 32)) (z := hi + 2 ^ 32) (k := .jmp 0)
        (ext_at rfl) (k_val _ _) (addE _ _) rfl
      rw [this]
      exact hL D
  intro hh hhu
  obtain ⟨t1, ht1⟩ : ∃ z, z = t / 2 ^ 32 := ⟨_, rfl⟩
  rw [← ht1] at hhu
  obtain ⟨Qs, hQs⟩ : ∃ z, z = Q1 * 2 ^ 32 := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ z, z = Qs + Q2 := ⟨_, rfl⟩
  have u64 : u < 2 ^ 64 := by omega
  have s64 : s < 2 ^ 64 := by omega
  have s0 : 0 < s := by omega
  -- the last lines
  have last : ∀ L : List Nat, L.length = 34 → L[21]? = some Q1 → L[28]? = some Q2 → L[32]? = some (T2 + R2) → L[33]? = some T2 →
      ∃ L', ∀ D, (highLast n r x).run S N D (ext e n L) m = (T.jmp 0).run S N D ((ext e n L').set x (w (quot r a' b' d'))) m := by
    intro L len l1 l2 l3 l4
    cases r with
    | down =>
      refine ⟨L ++ [Qs], fun D => ?_⟩
      unfold highLast
      refine Eq.trans (go (z := Qs) (ext_at l1) (k_val _ _) (nm hQs (lshE _ 32 (by decide))) len.symm) ?_
      refine Eq.trans (goLast (z := quot .down a' b' d') (ext_at (z := Qs) (by rw [List.getElem?_append_right (by omega), len]; rfl))
        (ext_at (z := Q2) (by rw [List.getElem?_append_left (by omega)]; exact l2)) (nm ?_ (addE _ _))) rfl
      rw [quot, down_, hQs]
    | up =>
      have e1 : (L ++ [Qs])[34]? = some Qs := by rw [List.getElem?_append_right (by omega), len]; rfl
      have e2 : (L ++ [Qs])[28]? = some Q2 := by rw [List.getElem?_append_left (by omega)]; exact l2
      have e3 : (L ++ [Qs] ++ [qq])[32]? = some (T2 + R2) := by rw [List.getElem?_append_left (by simp [len]), List.getElem?_append_left (by omega)]; exact l3
      have e4 : (L ++ [Qs] ++ [qq])[33]? = some T2 := by rw [List.getElem?_append_left (by simp [len]), List.getElem?_append_left (by omega)]; exact l4
      have e5 : (L ++ [Qs] ++ [qq])[35]? = some qq := by rw [List.getElem?_append_right (by simp [len])]; simp [len]
      refine ⟨L ++ [Qs] ++ [qq], fun D => ?_⟩
      unfold highLast
      refine Eq.trans (go (z := Qs) (ext_at l1) (k_val _ _) (nm hQs (lshE _ 32 (by decide))) len.symm) ?_
      refine Eq.trans (go (z := qq) (ext_at e1) (ext_at e2) (nm hqq (addE _ _)) (by simp [len])) ?_
      have cl := Quotient.ceil (P := a' * b') h0
      have c0 := cv (op := .eq) (ext_at (e := e) (n := n) e3) (ext_at (e := e) (n := n) e4)
      by_cases z : R2 = 0
      · have : evalJcc64 .eq (w (T2 + R2)) (w T2) = true := by rw [z, Nat.add_zero, eq_iff d2b d2b]
        refine Eq.trans (run_t (by rw [c0]; exact this)) ?_
        simp only [T.run, Ins.step]
        rw [ext_at e5, quot, cl, ite_eq_left (rem_.mpr z), down_, hqq, hQs]
      · have : ¬ evalJcc64 .eq (w (T2 + R2)) (w T2) = true := by
          simp only [evalJcc64, beq_iff_eq]
          intro c
          have := congrArg UInt64.toNat c
          rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at this
          omega
        refine Eq.trans (run_f (by rw [c0]; exact this)) ?_
        have := goLast (S := S) (N := N) (D := D) (m := m) (e := e) (n := n) (t := x) (k := .jmp 0) (z := qq + 1) (ext_at e5) (k_val 1 _) (addE _ _)
        rw [this, quot, cl, ite_eq_right (fun c => z (rem_.mp c)), down_, hqq, hQs]
  -- the second digit
  have second : ∀ L : List Nat, L.length = 27 → L[2]? = some E → L[4]? = some lo → L[19]? = some s → L[20]? = some E0 → L[21]? = some Q1 →
      L[25]? = some (T1 + R1) → L[26]? = some T1 →
      ∃ L', ∀ D, (highSecond n r x).run S N D (ext e n L) m = (T.jmp 0).run S N D ((ext e n L').set x (w (quot r a' b' d'))) m := by
    intro L len l2 l4 l19 l20 l21 l25 l26
    have old : ∀ (K : List Nat) i z, L[i]? = some z → i < 27 → (L ++ K)[i]? = some z := fun K i z h k => by rw [List.getElem?_append_left (by omega)]; exact h
    have new : ∀ (K : List Nat) i z, K[i]? = some z → (L ++ K)[27 + i]? = some z := fun K i z h => by
      rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]; exact h
    obtain ⟨L', hL'⟩ := last (((L ++ [R1, p, g, g', w0, G, T2]).set 28 Q2).set 32 (T2 + R2)) (by simp [len])
      (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact old _ 21 _ l21 (by decide))
      (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp [len])])
      (by rw [List.getElem?_set_self (by simp [len])])
      (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]; exact new _ 6 _ rfl)
    refine ⟨L', fun D => ?_⟩
    rw [← hL' D]
    unfold highSecond
    simp only [T.seq, List.foldr_cons, List.foldr_nil]
    refine Eq.trans (go (z := R1) (ext_at l25) (ext_at l26) (nm (by omega) (subE (Nat.le_add_right _ _))) len.symm) ?_
    refine Eq.trans (go (z := p) (ext_at (new [R1] 0 _ rfl)) (ext_at (old _ 19 _ l19 (by decide))) (nm hp (divE (by omega) s64 s0)) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    refine Eq.trans (go (z := g) (ext_at (new [R1, p] 0 _ rfl)) (ext_at (old _ 19 _ l19 (by decide))) (nm hg (modE (by omega) s64 s0)) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    refine Eq.trans (go (z := g') (ext_at (new [R1, p, g] 2 _ rfl)) (k_val _ _) (nm hg' (lshE _ 32 (by decide))) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    refine Eq.trans (go (z := w0) (ext_at (old _ 4 _ l4 (by decide))) (k_val _ _) (nm hw0 (loE _ (by omega))) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    refine Eq.trans (go (z := G) (ext_at (new [R1, p, g, g', w0] 3 _ rfl)) (ext_at (new [R1, p, g, g', w0] 4 _ rfl)) (nm hG (addE _ _)) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    refine Eq.trans (go (z := T2) (ext_at (new [R1, p, g, g', w0, G] 1 _ rfl)) (ext_at (old _ 20 _ l20 (by decide))) (nm hT2 (mulE _ _)) (by simp [len])) ?_
    rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
    rw [run_join]
    exact fix_ok (Q := Q2) (R := R2) (new [R1, p, g, g', w0, G, T2] 5 _ rfl) (new [R1, p, g, g', w0, G, T2] 6 _ rfl) (new [R1, p, g, g', w0, G, T2] 1 _ rfl)
      (old _ 2 _ l2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) d2a d2b E1 E2 d2c d2d d2e
  -- the first
  obtain ⟨L', hL'⟩ := second [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi, hh, t1, u, s, E0, Q1, c, c', w1, T1 + R1, T1] rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨L', fun D => ?_⟩
  rw [← hL' D]
  unfold highFirst
  simp only [T.seq, List.foldr_cons, List.foldr_nil]
  step nm ht1 (rshE 32 (by omega) (by decide))
  step nm hhu.symm (addE _ _)
  step nm hs (rshE 32 E1 (by decide))
  step nm hE0 (loE _ E1)
  step nm hq (divE u64 s64 s0)
  step nm hc (modE u64 s64 s0)
  step nm hc' (lshE _ 32 (by decide))
  step nm hw1 (rshE 32 (by omega) (by decide))
  step nm hH (addE _ _)
  step nm hT1 (mulE _ _)
  rw [run_join]
  exact fix_ok (Q := Q1) (R := R1) (l := [2 ^ 64 - 1, M, E, A, lo, A0, A1, B0, z0, z, y1, z1, B1, y2, t, hi, hh, t1, u, s, E0, q, c, c', w1, H, T1])
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) d1a d1b E1 E2 d1c d1d d1e

end

end SolanaLift.Surface
