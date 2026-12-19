import Dsig.Verifier.WiringCRuns
import Dsig.Tactics.StdAxioms

/-! # A family's weight in closed form

`WiringC.famAt` sums one port-copy family (`WiringSpec.Fam`) of a slab key's wiring at a block's
point: port `p` of instance `i` is record `p + 2^pv i` of the family's block, so at the block placed
at `base` it is the absolute index `p + 2^pv (B + i)` of the index coordinates `6 .. μ`,
`B = base / 2^(6 + pv)`. This module proves, at the model instance `WiringCSound.instModel`:

* `bandAbs_eq`: `Σ_j eq(zb .. zb + nz, k + j) · eq(X, x + j)` from a diagonal table, group by group
  of 64 indices (`WiringCRuns.band_eq` per group);
* `eqPre_eq`: the prefix sum `Σ_{y < c} eq(z, y)` bit by bit;
* `tabFind_spec`, `famTables_eq`, `FamTabs`: the family tables `WiringC.evalAt` pushes and the
  table a port reads;
* `famPort_eq`: one witness port is the sum over the instances;
* `famAt_eq`: the family's value is `famSum`, its runs' sum with absolute record indices;
* `famSum_hi`: that sum is the placed block's `hiScale` times `WiringSpec.Wiring.contrib` of the
  family, which `WiringCEval.blockAt_weight` reads.

In characteristic two (`h2`; the field is `GF(2^320)`): a band takes a difference of prefix sums as
their sum, and the instances' range sum of a broadcast port is a prefix sum. -/

namespace Dsig.Verifier.WiringCFam

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Verifier.WiringCWords Dsig.Verifier.WiringCRuns
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_append eqVec_add_pow sumTo_mul_right_local
  sumTo_eqVec_full sumTo_comm_local)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {F : Type} [LawfulCommRing F]

/-! ## A band over absolute indices -/

section bandAbs

variable {env : Env F}

/-- **A band over absolute indices.** With the diagonal table of `zb .. zb + 6` against
`xb .. xb + 6` at `td` (`hT`), `bandAbs` adds `Σ_{j < m} eq(zb .. zb + nz, k + j) · eq(xb .. xb + nx,
x + j)` to `acc`, for `6 ≤ nz`, `6 ≤ nx`. In characteristic two. -/
theorem bandAbs_eq (h2 : Char2 F) (L : List F) (td zb nz xb nx : UInt64)
    (hT : ∀ i, i < 4160 → L.getD (td.toNat + i) (CommRingOps.zero : F) = diag (vec env.x zb 6) (vec env.x xb 6) (i / 65) (i % 65))
    (htd : td.toNat + 4160 < 2 ^ 64) (hnz : 6 ≤ nz.toNat) (hnx : 6 ≤ nx.toNat) :
    ∀ (m k x : UInt64) (acc : Model env), k.toNat + m.toNat < 2 ^ 64 → x.toNat + m.toNat < 2 ^ 63 →
      (bandAbs (H := Model env) L td zb nz xb nx k x m acc : F) =
        add (acc : F) (sumTo (fun j => mul (eqVec (vec env.x zb nz) (k.toNat + j))
          (eqVec (vec env.x xb nx) (x.toNat + j))) m.toNat) := by
  suffices H : ∀ M (m k x : UInt64) (acc : Model env), m.toNat = M → k.toNat + m.toNat < 2 ^ 64 →
      x.toNat + m.toNat < 2 ^ 63 →
      (bandAbs (H := Model env) L td zb nz xb nx k x m acc : F) =
        add (acc : F) (sumTo (fun j => mul (eqVec (vec env.x zb nz) (k.toNat + j))
          (eqVec (vec env.x xb nx) (x.toNat + j))) m.toNat) from
    fun m k x acc => H _ m k x acc rfl
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
  intro m k x acc hM hk hx
  rw [bandAbs]
  by_cases h0 : 0 < m
  · rw [dite_eq_left h0]
    dsimp only
    have hm0 : 0 < m.toNat := UInt64.lt_iff_toNat_lt.1 h0
    have hok : (k &&& 63).toNat = k.toNat % 64 := and63 k
    have h64 : ((64 : UInt64) - (k &&& 63)).toNat = 64 - k.toNat % 64 := by
      rw [u_sub (by rw [hok]; simp only [UInt64.reduceToNat]; omega), hok]; rfl
    generalize hs : (if m ≤ 64 - (k &&& 63) then m else 64 - (k &&& 63)) = s
    have hsN : s.toNat = min m.toNat (64 - k.toNat % 64) := by
      rw [← hs]
      by_cases hc : m ≤ 64 - (k &&& 63)
      · rw [ite_eq_left hc]; have := UInt64.le_iff_toNat_le.1 hc; rw [h64] at this; omega
      · rw [ite_eq_right hc]; have := mt UInt64.le_iff_toNat_le.2 hc; rw [h64] at this ⊢; omega
    have hs1 : 1 ≤ s ∧ s ≤ m := ⟨UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega),
      UInt64.le_iff_toNat_le.2 (by omega)⟩
    rw [dite_eq_left hs1]
    have hms : (m - s).toNat = m.toNat - s.toNat := u_sub (by omega)
    have hks : (k + s).toNat = k.toNat + s.toNat := u_add (by omega)
    have hxs : (x + s).toNat = x.toNat + s.toNat := u_add (by omega)
    rw [ih (m - s).toNat (by omega) (m - s) (k + s) (x + s) _ rfl (by omega) (by omega)]
    -- the chunk inside one group of 64 indices
    have hb := band_eq (env := env) h2 L td xb nx zb hT htd hnx s (k &&& 63) x (WiringC.zero : Model env)
      (by rw [hok]; omega) (by omega)
    have hb' : (band (H := Model env) L td xb nx (k &&& 63) x s (WiringC.zero : Model env) : F) =
        sumTo (fun j => mul (eqVec (vec env.x zb 6) (k.toNat % 64 + j)) (eqVec (vec env.x xb nx) (x.toNat + j)))
          s.toNat := by
      rw [hb, zero_def, zero_add, hok]
    have hz : 6 ≤ (vec env.x zb nz).length := by rw [vec_length]; exact hnz
    have hchunk : sumTo (fun j => mul (eqVec (vec env.x zb nz) (k.toNat + j))
        (eqVec (vec env.x xb nx) (x.toNat + j))) s.toNat =
        mul (band (H := Model env) L td xb nx (k &&& 63) x s (WiringC.zero : Model env) : F)
          (eqVec (vec env.x (zb + 6) (nz - 6)) (k >>> 6).toNat) := by
      rw [hb', ← sumTo_mul_right_local]
      apply sumTo_congr
      intro j hj
      rw [WiringSumsSplit.eqVec_split _ 6 _ hz, rho_take zb nz hnz, rho_drop zb nz hnz,
        u_shr _ _ (by decide),
        ← eqVec6 (vec env.x zb 6) (vec_length _ _ _) (k.toNat + j),
        show (k.toNat + j) % 64 = k.toNat % 64 + j by omega,
        show (k.toNat + j) / 2 ^ 6 = k.toNat / 2 ^ (6 : UInt64).toNat by
          simp only [UInt64.reduceToNat]; omega]
      field_alg
    have hacc : ((if Ops.isZero (band (H := Model env) L td xb nx (k &&& 63) x s (WiringC.zero : Model env)) then acc
        else Ops.addEqMul acc (band (H := Model env) L td xb nx (k &&& 63) x s (WiringC.zero : Model env)) (zb + 6) (nz - 6)
          (k >>> 6) : Model env) : F) =
        add (acc : F) (sumTo (fun j => mul (eqVec (vec env.x zb nz) (k.toNat + j))
          (eqVec (vec env.x xb nx) (x.toNat + j))) s.toNat) := by
      rw [hchunk]
      split
      · next hz0 =>
        have e0 := env.isZ_ok _ (by rwa [isZero_def] at hz0)
        rw [e0, zero_mul, add_zero]
      · rfl
    rw [hacc, add_assoc]
    congr 1
    have hsplit := sumTo_add_len (fun j => mul (eqVec (vec env.x zb nz) (k.toNat + j))
      (eqVec (vec env.x xb nx) (x.toNat + j))) s.toNat (m.toNat - s.toNat)
    rw [show s.toNat + (m.toNat - s.toNat) = m.toNat by omega] at hsplit
    rw [hsplit, hms, hks, hxs]
    congr 1
    apply sumTo_congr
    intro l _
    rw [Nat.add_assoc, Nat.add_assoc]
  · rw [dite_eq_right h0]
    have : m.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.2 h0; simp only [UInt64.reduceToNat] at this; omega
    rw [this]
    exact (add_zero _).symm

end bandAbs

/-! ## The prefix sum of `eq` -/

section eqPre

variable {env : Env F}

theorem vec_succ (x : List F) (b u : UInt64) (hu : 0 < u.toNat) :
    vec x b u = vec x b (u - 1) ++ [x.getD (b + (u - 1)).toNat (CommRingOps.zero : F)] := by
  have h1 : (u - 1).toNat = u.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
  unfold vec
  rw [h1, show u.toNat = (u.toNat - 1) + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 3
  rw [← h1, UInt64.ofNat_toNat]

theorem mod_two_pow_succ (c m : Nat) : c % 2 ^ (m + 1) = c % 2 ^ m + (if c.testBit m then 2 ^ m else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (c / 2 ^ m) (show 0 < 2 by decide)
  by_cases h : c / 2 ^ m % 2 = 1
  · rw [h]; simp
  · have h0 : c / 2 ^ m % 2 = 0 := by omega
    rw [h0]; simp

/-- **The prefix sum, bit by bit.** `eqPreGo b c u acc pre` is `acc + pre · Σ_{y < c mod 2^u} eq(b ..
b + u, y)`. In characteristic two. -/
theorem eqPreGo_eq (h2 : Char2 F) (b c : UInt64) : ∀ (U : Nat) (u : UInt64) (acc pre : Model env),
    u.toNat = U → U < 64 →
    (eqPreGo (H := Model env) b c u acc pre : F) =
      add (acc : F) (mul (pre : F) (sumTo (eqVec (vec env.x b u)) (c.toNat % 2 ^ u.toNat))) := by
  intro U
  induction U with
  | zero =>
    intro u acc pre hu _
    rw [eqPreGo, dite_eq_right (by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega), hu]
    show _ = add _ (mul _ (sumTo _ (c.toNat % 1)))
    rw [Nat.mod_one]
    show (acc : F) = add acc (mul pre (CommRingOps.zero : F))
    rw [mul_zero, add_zero]
  | succ m ih =>
    intro u acc pre hu h64
    have h0 : 0 < u := UInt64.lt_iff_toNat_lt.2 (by simp only [UInt64.reduceToNat]; omega)
    have hu1 : (u - 1).toNat = m := by rw [u_sub (by simp only [UInt64.reduceToNat]; omega), hu]; rfl
    rw [eqPreGo, dite_eq_left h0]
    dsimp only
    have hbit : bit c (u - 1) = c.toNat.testBit m := by
      have := bit_eq c m (by omega)
      rwa [show UInt64.ofNat m = u - 1 from by rw [← hu1, UInt64.ofNat_toNat]] at this
    have hv := vec_succ env.x b u (by omega)
    have hl : (vec env.x b (u - 1)).length = m := by rw [vec_length, hu1]
    generalize hz : env.x.getD (b + (u - 1)).toNat zero = z at hv
    -- the sums over the first `m` coordinates, extended by the top one
    have hlow : ∀ y, y < 2 ^ m → eqVec (vec env.x b u) y =
        mul (eqVec (vec env.x b (u - 1)) y) (add (CommRingOps.one : F) z) := by
      intro y hy
      rw [hv, eqVec_append, hl, Nat.div_eq_of_lt hy]
      show _ = mul _ (add (CommRingOps.one : F) z)
      simp only [eqVec, Nat.zero_mod, Nat.zero_div, show (0 : Nat) ≠ 1 from by decide, ite_false, mul_one]
    have hhigh : ∀ y, y < 2 ^ m → eqVec (vec env.x b u) (2 ^ m + y) = mul (eqVec (vec env.x b (u - 1)) y) z := by
      intro y hy
      rw [hv, eqVec_append, hl]
      have e1 := eqVec_add_pow (vec env.x b (u - 1)) y 1
      rw [hl, Nat.mul_one] at e1
      rw [Nat.add_comm, e1, show (y + 2 ^ m) / 2 ^ m = 1 by
        rw [Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hy]]
      simp only [eqVec, Nat.one_mod, ite_true, mul_one]
    have hr := Nat.mod_lt c.toNat (Nat.two_pow_pos m)
    have hfull := sumTo_eqVec_full h2 (vec env.x b (u - 1))
    rw [hl] at hfull
    by_cases hc : c.toNat.testBit m
    · rw [hbit, ite_eq_left_of hc, ih (u - 1) _ _ hu1 (by omega), hu, mod_two_pow_succ, ite_eq_left_of hc,
        Nat.add_comm, sumTo_add_len]
      rw [sumTo_congr _ (fun y hy => hlow y hy), sumTo_congr _ (fun y hy => hhigh y (by omega)),
        sumTo_mul_right_local, sumTo_mul_right_local, hfull]
      simp only [add_def, mul_def, one_def, coord_def, hz, hu1]
      field_alg
    · rw [hbit, ite_eq_right_of_not' (by simpa using hc), ih (u - 1) _ _ hu1 (by omega), hu,
        mod_two_pow_succ, ite_eq_right_of_not' (by simpa using hc), Nat.add_zero]
      rw [sumTo_congr _ (fun y hy => hlow y (by omega)), sumTo_mul_right_local]
      simp only [add_def, mul_def, one_def, coord_def, hz, hu1]
      field_alg

/-- **The prefix sum of `eq`.** `Σ_{y < c} eq(b .. b + K, y)` for `c ≤ 2^K`, `K < 64`. -/
theorem eqPre_eq (h2 : Char2 F) (b K c : UInt64) (hK : K.toNat < 64) (hc : c.toNat ≤ 2 ^ K.toNat) :
    (eqPre (H := Model env) b K c : F) = sumTo (eqVec (vec env.x b K)) c.toNat := by
  unfold eqPre
  by_cases he : c == pow2 K
  · rw [ite_eq_left_of he]
    have : c.toNat = 2 ^ K.toNat := by rw [beq_iff_eq] at he; rw [he, pow2_toNat _ hK]
    have hf := sumTo_eqVec_full h2 (vec env.x b K)
    rw [vec_length] at hf
    rw [this, hf]; rfl
  · rw [ite_eq_right_of_not' he, eqPreGo_eq h2 b c K.toNat K _ _ rfl hK, zero_def, one_def, zero_add, one_mul]
    have : c.toNat < 2 ^ K.toNat := by
      have hne : c.toNat ≠ 2 ^ K.toNat := fun e => he (by rw [beq_iff_eq, ← UInt64.toNat_inj, e, pow2_toNat _ hK])
      omega
    rw [Nat.mod_eq_of_lt this]

end eqPre

/-! ## The family tables -/

section tabs

/-- What `tabFind` returns, when below `nT`, is a table whose pair is `(zb, xo)`. -/
theorem tabFind_spec {H T : Type} [Ops H T] (od nT zb xo k : UInt64) (h : tabFind H od nT zb xo k < nT) :
    rd H (od + 2 * tabFind H od nT zb xo k) = zb ∧ rd H (od + 2 * tabFind H od nT zb xo k + 1) = xo := by
  induction k using tabFind.induct H od nT zb xo with
  | case1 k hk hm =>
    rw [tabFind, dite_eq_left hk, ite_eq_left_of hm]
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact hm
  | case2 k hk hm ih =>
    rw [tabFind, dite_eq_left hk, ite_eq_right_of_not' hm] at h ⊢
    exact ih h
  | case3 k hk =>
    rw [tabFind, dite_eq_right hk] at h
    exact absurd h (fun h' => by have := UInt64.lt_iff_toNat_lt.1 h'; omega)

variable {env : Env F}

/-- The family tables `famTables` pushes, the first `k`. -/
def famTabList (env : Env F) (od wb : UInt64) : Nat → List F
  | 0 => []
  | k + 1 => famTabList env od wb k ++
      diagList (vec env.x (env.w (od + 2 * UInt64.ofNat k)) 6) (vec env.x (wb + env.w (od + 2 * UInt64.ofNat k + 1)) 6) 4160

theorem famTabList_length (od wb : UInt64) : ∀ k, (famTabList env od wb k).length = 4160 * k
  | 0 => rfl
  | k + 1 => by simp only [famTabList, List.length_append, famTabList_length od wb k, diagList_length]; omega

/-- **The family tables.** `famTables` appends the `nT` diagonal tables of the pairs at `od`. -/
theorem famTables_eq (t : List F) (od nT wb : UInt64) (ht : t.length + 4160 * nT.toNat < 2 ^ 64) :
    famTables (H := Model env) t od nT wb = t ++ famTabList env od wb nT.toNat := by
  unfold famTables
  refine loop_inv nT _ t (fun k a => k ≤ nT.toNat → a = t ++ famTabList env od wb k)
    (fun _ => by simp [famTabList]) (fun k a hk ih => fun _ => ?_) (Nat.le_refl _)
  have hk' : k < nT.toNat := by simpa using hk
  rw [ih (by omega), diagTable_eq _ _ _ (by simp only [List.length_append, famTabList_length]; omega)]
  simp only [famTabList, List.append_assoc, rd]
  rfl

theorem famTabList_get (od wb : UInt64) (nT k i : Nat) (hk : k < nT) (hi : i < 4160) :
    (famTabList env od wb nT).getD (4160 * k + i) zero =
      diag (vec env.x (env.w (od + 2 * UInt64.ofNat k)) 6) (vec env.x (wb + env.w (od + 2 * UInt64.ofNat k + 1)) 6)
        (i / 65) (i % 65) := by
  induction nT with
  | zero => omega
  | succ N ih =>
    simp only [famTabList]
    by_cases hkN : k < N
    · rw [getD_append_left _ _ _ (by rw [famTabList_length]; omega), ih hkN]
    · have : k = N := by omega
      subst this
      rw [show 4160 * k + i = (famTabList env od wb k).length + i by rw [famTabList_length],
        getD_append_right, diagList_get _ _ _ _ hi]

end tabs

/-! ## One witness port, the slot side, the broadcast sum -/

section port

variable {env : Env F}

/-- The family tables at `tb + 16512` (`hT`): table `k < nT` is the diagonal table of its pair. -/
def TabsAt (env : Env F) (L : List F) (tb mu od nT : UInt64) : Prop :=
  ∀ k : UInt64, k.toNat < nT.toNat → ∀ j, j < 4160 →
    L.getD ((tb + 16512 + 4160 * k).toNat + j) (CommRingOps.zero : F) =
      diag (vec env.x (rd (Model env) (od + 2 * k)) 6) (vec env.x (mu + rd (Model env) (od + 2 * k + 1)) 6)
        (j / 65) (j % 65)

/-- **One witness port.** `famPort` is `Σ_{i < nI} eq(zb .. μ, B + i) · eq(ρ_≥gs, off + i · st)`,
`ρ_≥gs` the `n - gs` coordinates from `μ + gs`, given the broadcast sum `q` (`hq`) and the family
tables (`hT`). In characteristic two. -/
theorem famPort_eq (h2 : Char2 F) (L : List F) (tb mu n gs zb nI B : UInt64) (q : Model env)
    (od nT off st : UInt64)
    (hq : (q : F) = sumTo (fun i => eqVec (vec env.x zb (mu - zb)) (B.toNat + i)) nI.toNat)
    (hT : TabsAt env L tb mu od nT) (htb : tb.toNat + 16512 + 4160 * nT.toNat < 2 ^ 63)
    (hmu : mu.toNat < 64) (hzb : zb.toNat ≤ mu.toNat) (hgs : gs.toNat ≤ n.toNat) (hn : n.toNat ≤ 64)
    (hB : B.toNat + nI.toNat < 2 ^ 63)
    (hpos : off.toNat + (nI.toNat - 1) * st.toNat < 2 ^ 62) (hnI : nI.toNat < 2 ^ 32) :
    (famPort (H := Model env) L tb mu n gs zb nI B q od nT off st : F) =
      sumTo (fun i => mul (eqVec (vec env.x zb (mu - zb)) (B.toNat + i))
        (eqVec (vec env.x (mu + gs) (n - gs)) (off.toNat + i * st.toNat))) nI.toNat := by
  unfold famPort
  by_cases h0 : st == 0
  · rw [ite_eq_left_of h0, mulz_def, eq_def, hq, ← sumTo_mul_left]
    have : st.toNat = 0 := by rw [beq_iff_eq] at h0; rw [h0]; rfl
    apply sumTo_congr; intro i _
    rw [this, Nat.mul_zero, Nat.add_zero]; exact mul_comm _ _
  rw [ite_eq_right_of_not' h0]
  dsimp only
  have he : (tzOf st).toNat ≤ 63 := tzFrom_le _ _
  have hdirect : (sum (H := Model env) nI fun i => mulz (Ops.eq (mu + gs) (n - gs) (off + i * st) : Model env)
      (Ops.eq zb (mu - zb) (B + i)) : F) =
      sumTo (fun i => mul (eqVec (vec env.x zb (mu - zb)) (B.toNat + i))
        (eqVec (vec env.x (mu + gs) (n - gs)) (off.toNat + i * st.toNat))) nI.toNat := by
    rw [sum_eq]
    apply sumTo_congr; intro i hi
    have hi64 : (UInt64.ofNat i).toNat = i := u_ofNat (by omega)
    have hm : (UInt64.ofNat i * st).toNat = i * st.toNat := by
      rw [u_mul (by rw [hi64]; have : i * st.toNat ≤ (nI.toNat - 1) * st.toNat :=
        Nat.mul_le_mul_right _ (by omega); omega), hi64]
    have hp : (off + UInt64.ofNat i * st).toNat = off.toNat + i * st.toNat := by
      rw [u_add (by rw [hm]; have : i * st.toNat ≤ (nI.toNat - 1) * st.toNat :=
        Nat.mul_le_mul_right _ (by omega); omega), hm]
    rw [mulz_def, eq_def, eq_def, hp, u_add (by rw [hi64]; omega), hi64]
    exact mul_comm _ _
  generalize hk : (if st == pow2 (tzOf st) then tabFind (Model env) od nT zb (gs + tzOf st) 0 else nT) = k
  by_cases hc : (k < nT && zb + 6 ≤ mu && gs + tzOf st + 6 ≤ n) = true
  · rw [ite_eq_left_of hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hkn, hz6⟩, hg6⟩ := hc
    have hkn' : k.toNat < nT.toNat := UInt64.lt_iff_toNat_lt.1 hkn
    -- the stride is `2 ^ e` and table `k` has the pair `(zb, gs + e)`
    have hpw : (st == pow2 (tzOf st)) = true := by
      cases hb : (st == pow2 (tzOf st)) with
      | true => rfl
      | false =>
        rw [hb] at hk
        simp only [Bool.false_eq_true, ite_false] at hk
        rw [← hk] at hkn'; omega
    rw [ite_eq_left_of hpw] at hk
    have hspec := tabFind_spec (H := Model env) od nT zb (gs + tzOf st) 0 (by rw [hk]; exact hkn)
    rw [hk] at hspec
    generalize tzOf st = e at he hpw hk hg6 hspec
    have hst : st.toNat = 2 ^ e.toNat := by rw [beq_iff_eq] at hpw; rw [hpw, pow2_toNat _ (by omega)]
    have hz6' : zb.toNat + 6 ≤ mu.toNat := by
      have h1 := UInt64.le_iff_toNat_le.1 hz6
      have h2 : (zb + 6).toNat = zb.toNat + 6 := u_add (by simp only [UInt64.reduceToNat]; omega)
      omega
    have hg6' : gs.toNat + e.toNat + 6 ≤ n.toNat := by
      have h1 := UInt64.le_iff_toNat_le.1 hg6
      have h2 : (gs + e).toNat = gs.toNat + e.toNat := u_add (by omega)
      have h3 : (gs + e + 6).toNat = (gs + e).toNat + 6 := u_add (by rw [h2]; simp only [UInt64.reduceToNat]; omega)
      omega
    have htd : (tb + 16512 + 4160 * k).toNat = tb.toNat + 16512 + 4160 * k.toNat := by
      have h1 : (4160 * k).toNat = 4160 * k.toNat := u_mul (by simp only [UInt64.reduceToNat]; omega)
      have h2 : (tb + 16512).toNat = tb.toNat + 16512 := u_add (by simp only [UInt64.reduceToNat]; omega)
      rw [u_add (by rw [h1, h2]; omega), h1, h2]
    have hTk : ∀ j, j < 4160 → L.getD ((tb + 16512 + 4160 * k).toNat + j) (CommRingOps.zero : F) =
        diag (vec env.x zb 6) (vec env.x (mu + gs + e) 6) (j / 65) (j % 65) := by
      intro j hj
      rw [hT k hkn' j hj, hspec.1, hspec.2, UInt64.add_assoc]
    have hmz : 6 ≤ (mu - zb).toNat := by rw [u_sub hzb]; omega
    have hnx : 6 ≤ (n - gs - e).toNat := by
      have hng : (n - gs).toNat = n.toNat - gs.toNat := u_sub hgs
      rw [u_sub (by rw [hng]; omega), hng]; omega
    have hoff : (off >>> e).toNat = off.toNat / 2 ^ e.toNat := u_shr _ _ (by omega)
    rw [mulz_def, bandAbs_eq h2 L _ zb (mu - zb) (mu + gs + e) (n - gs - e) hTk (by rw [htd]; omega) hmz hnx
      nI B (off >>> e) _ (by omega) (by rw [hoff]; have := Nat.div_le_self off.toNat (2 ^ e.toNat); omega),
      zero_def, zero_add, eq_def, ← sumTo_mul_right_local]
    apply sumTo_congr; intro i _
    -- `eq(ρ_≥gs, off + i 2^e)` splits at `e`
    have hX : e.toNat ≤ (vec env.x (mu + gs) (n - gs)).length := by
      rw [vec_length, u_sub hgs]; omega
    rw [hst, WiringSumsSplit.eqVec_split _ e.toNat _ hX, vec_take env.x _ _ e (by
        rw [u_sub hgs]; omega),
      vec_drop env.x _ _ e (by rw [u_sub hgs]; omega), hoff]
    have h1 := eqVec_add_pow (vec env.x (mu + gs) e) off.toNat i
    rw [vec_length] at h1
    rw [show off.toNat + i * 2 ^ e.toNat = off.toNat + 2 ^ e.toNat * i by rw [Nat.mul_comm], h1,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    field_alg
  · rw [ite_eq_right_of_not' hc]
    exact hdirect

/-- **The slot side.** Per instance, a band of its `P` records against its `P` slot units. -/
theorem slot_eq (h2 : Char2 F) (L : List F) (td mu n gd nI B pv d0 pq P : UInt64)
    (hT : ∀ j, j < 4160 → L.getD (td.toNat + j) (CommRingOps.zero : F) =
      diag (vec env.x 6 6) (vec env.x (mu + gd) 6) (j / 65) (j % 65))
    (htd : td.toNat + 4160 < 2 ^ 64) (hmu : 12 ≤ mu.toNat) (hgd : gd.toNat + 6 ≤ n.toNat)
    (hpv : pv.toNat < 64) (hpq : pq.toNat < 64)
    (hk : (B.toNat + nI.toNat) * 2 ^ pv.toNat + P.toNat < 2 ^ 63)
    (hx : d0.toNat + (nI.toNat - 1) * 2 ^ pq.toNat + P.toNat < 2 ^ 62) :
    (loop nI (fun acc i => bandAbs (H := Model env) L td 6 (mu - 6) (mu + gd) (n - gd) ((B + i) <<< pv)
        (d0 + (i <<< pq)) P acc) 0 (WiringC.zero : Model env) : F) =
      sumTo (fun i => sumTo (fun p => mul (eqVec (vec env.x 6 (mu - 6)) ((B.toNat + i) * 2 ^ pv.toNat + p))
        (eqVec (vec env.x (mu + gd) (n - gd)) (d0.toNat + i * 2 ^ pq.toNat + p))) P.toNat) nI.toNat := by
  rw [loop_eq]
  have hmz : 6 ≤ (mu - 6).toNat := by rw [u_sub (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
  have hnx : 6 ≤ (n - gd).toNat := by rw [u_sub (by exact UInt64.le_iff_toNat_le.2 (by omega))]; omega
  suffices h : ∀ m, m ≤ nI.toNat → ((List.range m).foldl (fun acc i => bandAbs (H := Model env) L td 6 (mu - 6)
      (mu + gd) (n - gd) ((B + UInt64.ofNat i) <<< pv) (d0 + (UInt64.ofNat i <<< pq)) P acc) (WiringC.zero : Model env) : F) =
      sumTo (fun i => sumTo (fun p => mul (eqVec (vec env.x 6 (mu - 6)) ((B.toNat + i) * 2 ^ pv.toNat + p))
        (eqVec (vec env.x (mu + gd) (n - gd)) (d0.toNat + i * 2 ^ pq.toNat + p))) P.toNat) m from h _ (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hi : (UInt64.ofNat m).toNat = m := u_ofNat (by have := nI.toNat_lt; omega)
    have hBn : B.toNat + nI.toNat ≤ (B.toNat + nI.toNat) * 2 ^ pv.toNat :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hpv2 : 2 ^ pv.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpq2 : 2 ^ pq.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hbm : (B.toNat + m) * 2 ^ pv.toNat ≤ (B.toNat + nI.toNat) * 2 ^ pv.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have hdm : m * 2 ^ pq.toNat ≤ (nI.toNat - 1) * 2 ^ pq.toNat := Nat.mul_le_mul_right _ (by omega)
    have hkb : ((B + UInt64.ofNat m) <<< pv).toNat = (B.toNat + m) * 2 ^ pv.toNat := by
      rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show pv.toNat < 64 from hpv), u_add (by rw [hi]; omega), hi,
        Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hxb : (d0 + (UInt64.ofNat m <<< pq)).toNat = d0.toNat + m * 2 ^ pq.toNat := by
      have hs : (UInt64.ofNat m <<< pq).toNat = m * 2 ^ pq.toNat := by
        rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show pq.toNat < 64 from hpq), hi, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      rw [u_add (by rw [hs]; omega), hs]
    rw [bandAbs_eq h2 L td 6 (mu - 6) (mu + gd) (n - gd) hT htd hmz hnx P _ _ _
      (by rw [hkb]; omega) (by rw [hxb]; omega), ih (by omega), hkb, hxb]
    rfl

/-- **The broadcast sum.** `eq(zb + iv .. μ, B / 2^iv) · Σ_{y < nI} eq(zb .. zb + iv, y)` is
`Σ_{i < nI} eq(zb .. μ, B + i)` for `B` a multiple of `2^iv` and `nI ≤ 2^iv`. -/
theorem bcast_eq (h2 : Char2 F) (mu zb iv nI B : UInt64) (hziv : zb.toNat + iv.toNat ≤ mu.toNat)
    (hmu : mu.toNat < 64) (hB : B.toNat % 2 ^ iv.toNat = 0) (hnI : nI.toNat ≤ 2 ^ iv.toNat) :
    (mulz (H := Model env) (Ops.eq (zb + iv) (mu - zb - iv) (B >>> iv)) (eqPre (H := Model env) zb iv nI) : F) =
      sumTo (fun i => eqVec (vec env.x zb (mu - zb)) (B.toNat + i)) nI.toNat := by
  have hiv : iv.toNat < 64 := by omega
  rw [mulz_def, eq_def, eqPre_eq h2 zb iv nI hiv hnI, ← sumTo_mul_left]
  apply sumTo_congr; intro i hi
  have hl : iv.toNat ≤ (vec env.x zb (mu - zb)).length := by
    rw [vec_length, u_sub (by omega)]; omega
  rw [WiringSumsSplit.eqVec_split _ iv.toNat _ hl, vec_take env.x _ _ iv (by
      rw [u_sub (by omega)]; omega),
    vec_drop env.x _ _ iv (by rw [u_sub (by omega)]; omega), u_shr _ _ hiv]
  have hBq : B.toNat = 2 ^ iv.toNat * (B.toNat / 2 ^ iv.toNat) := by
    have := Nat.div_add_mod B.toNat (2 ^ iv.toNat); omega
  have h1 := eqVec_add_pow (vec env.x zb iv) i (B.toNat / 2 ^ iv.toNat)
  rw [vec_length] at h1
  rw [show B.toNat + i = i + 2 ^ iv.toNat * (B.toNat / 2 ^ iv.toNat) by omega, h1,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (show i < 2 ^ iv.toNat by omega),
    Nat.zero_add]
  exact mul_comm _ _

end port

/-! ## The scratch list's tables -/

section tables

variable {env : Env F}

/-- The run table at `tb`. -/
def RunTab (env : Env F) (L : List F) (tb mu : UInt64) : Prop :=
  ∃ t pre : List F, tb.toNat = t.length ∧ L.length < 2 ^ 61 ∧
    L = t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++ pre

/-- The run table, the two unit diagonals and the family tables from `tb`, as `evalAt` pushes them
at a table point and index space of 12 coordinates or more. -/
def FamTabs (env : Env F) (L : List F) (tb mu : UInt64) : Prop :=
  ∃ t pre : List F, tb.toNat = t.length ∧ L.length < 2 ^ 61 ∧
    L = t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++
      (diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
          (famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ pre))

theorem FamTabs.tabs {L : List F} {tb mu : UInt64} (h : FamTabs env L tb mu) : Tabs env L tb mu := by
  obtain ⟨t, pre, htb, hL, he⟩ := h
  exact ⟨t, _, htb, hL, by rw [he]⟩

theorem FamTabs.run {L : List F} {tb mu : UInt64} (h : FamTabs env L tb mu) : RunTab env L tb mu := by
  obtain ⟨t, pre, htb, hL, he⟩ := h
  exact ⟨t, _, htb, hL, by rw [he]⟩

theorem FamTabs.len {L : List F} {tb mu : UInt64} (h : FamTabs env L tb mu) :
    tb.toNat + 16512 + 4160 * (nTab (Model env)).toNat ≤ L.length ∧ L.length < 2 ^ 61 := by
  obtain ⟨t, pre, htb, hL, he⟩ := h
  refine ⟨?_, hL⟩
  rw [he]; simp only [List.length_append, tableList_length, diagList_length, famTabList_length]; omega

theorem FamTabs.at {L : List F} {tb mu : UInt64} (h : FamTabs env L tb mu) :
    TabsAt env L tb mu (oFm (Model env) + 2) (nTab (Model env)) := by
  have hlen := h.len
  obtain ⟨t, pre, htb, hL, he⟩ := h
  intro k hk j hj
  have hkk : (tb + 16512 + 4160 * k).toNat = t.length + 16512 + 4160 * k.toNat := by
    have h1 : (4160 * k).toNat = 4160 * k.toNat := u_mul (by simp only [UInt64.reduceToNat]; omega)
    have h2 : (tb + 16512).toNat = tb.toNat + 16512 := u_add (by simp only [UInt64.reduceToNat]; omega)
    rw [u_add (by rw [h1, h2]; omega), h1, h2, htb]
  rw [hkk, he]
  have hre : t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++
      (diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++ diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160 ++
        (famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ pre)) =
      (t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++ diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160) ++
        (famTabList env (oFm (Model env) + 2) mu (nTab (Model env)).toNat ++ pre) := by simp only [List.append_assoc]
  rw [hre, show t.length + 16512 + 4160 * k.toNat + j =
      (t ++ tableList (vec env.x 0 6) (vec env.x mu 6) 4096 ++ diagList (vec env.x 6 6) (vec env.x (mu + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (mu + 5) 6) 4160).length + (4160 * k.toNat + j) by
      simp only [List.length_append, tableList_length, diagList_length]; omega,
    getD_append_right, getD_append_left _ _ _ (by rw [famTabList_length]; omega),
    famTabList_get _ _ _ _ _ hk hj, UInt64.ofNat_toNat]
  rfl

/-- The run bit weight of a unit of `2^g` bits, `g` 5 or 6, read from the run table. -/
def unitW (rb p6 : List F) (g w : Nat) : F :=
  if g = 6 then tabA rb p6 0 (w - 1) else add (tabA rb p6 0 (w - 1)) (tabA rb p6 32 (w - 1))

theorem unitBits_eq {L : List F} {tb mu : UInt64} (hT : Tabs env L tb mu) (g w : UInt64)
    (hw1 : 1 ≤ w.toNat) (hw : w.toNat ≤ 64) :
    (unitBits (H := Model env) L tb g w : F) = unitW (vec env.x 0 6) (vec env.x mu 6) g.toNat w.toNat := by
  have hw' : (w - 1).toNat = w.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
  have t0 := hT.tab 0 (w - 1) (by decide) (by rw [hw']; omega)
  have t32 := hT.tab 32 (w - 1) (by decide) (by rw [hw']; omega)
  rw [hw'] at t0 t32
  unfold unitBits unitW
  by_cases h6 : g == 6
  · rw [ite_eq_left_of h6, ite_eq_left_of (by rw [beq_iff_eq] at h6; rw [h6]; rfl), t0]; rfl
  · rw [ite_eq_right_of_not' h6, ite_eq_right_of_not' (fun e => h6 (by
      rw [beq_iff_eq, ← UInt64.toNat_inj, e]; rfl)), add_def, t0, t32]; rfl

/-- A run of `w` bits at the start of a unit of `2^g` bits, `g` 5 or 6: its bit weight times the
unit's `eq`. In characteristic two. -/
theorem runSum_unitG (h2 : Char2 F) (rb ρ : List F) (h6 : 6 ≤ ρ.length) (g w U : Nat) (hg : g = 5 ∨ g = 6)
    (hw1 : 1 ≤ w) (hw : w ≤ 2 ^ g) :
    runSum rb ρ (U * 2 ^ g) w = mul (unitW rb (ρ.take 6) g w) (eqVec (ρ.drop g) U) := by
  rcases hg with rfl | rfl
  · rw [runSum_unit32 h2 rb ρ _ w h6 hw1 (by rw [show (2 : Nat) ^ 5 = 32 from rfl] at hw ⊢; omega)]
    unfold unitW
    rw [show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
    rfl
  · rw [runSum_unit64 rb ρ _ w h6 hw1 (by rw [show (2 : Nat) ^ 6 = 64 from rfl] at hw ⊢; omega)]
    unfold unitW
    rw [show (2 : Nat) ^ 6 = 64 from rfl, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
    rfl

end tables

/-! ## A family's value -/

/-- A family's runs' sum with absolute record indices: port `p` of instance `i` is index
`p + 2^pv (B + i)` of `R` (the index coordinates `6 .. μ`), its runs' bits at `rb`. -/
def famSum (R rb ρ : List F) (f : Fam) (B : Nat) : F :=
  sumTo (fun i => sumTo (fun p => mul (eqVec R (p + 2 ^ f.pv * (B + i)))
    (add (runSum rb ρ (f.src i p) f.w) (runSum rb ρ (f.dst i p) f.w))) f.ports.length) f.n

section main

variable {env : Env F} (hw : WordsOk env.w) (hok : (decode env.w).ok)
include hw

omit hw in
theorem famAtN_ports (i : Nat) :
    (famAtN env.w i).ports.length = wd env.w (oFrN env.w + 8 * i + 6) ∧
    ∀ p, p < (famAtN env.w i).ports.length →
      (famAtN env.w i).off p = wd env.w (wd env.w (oFrN env.w + 8 * i + 7) + 2 * p) ∧
      (famAtN env.w i).stride p = wd env.w (wd env.w (oFrN env.w + 8 * i + 7) + 2 * p + 1) := by
  refine ⟨by simp [famAtN], fun p hp => ?_⟩
  have hp' : p < wd env.w (oFrN env.w + 8 * i + 6) := by simpa [famAtN] using hp
  unfold Fam.off Fam.stride
  simp only [famAtN]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp']
  exact ⟨rfl, rfl⟩

omit hw in
/-- A port's word read by the code. -/
theorem portWord (ap : UInt64) (apN P : Nat) (hap : ap.toNat = apN) (hP : apN + 2 * P < 2 ^ 63) (p : Nat)
    (hp : p < P) :
    (rd (Model env) (ap + 2 * UInt64.ofNat p)).toNat = wd env.w (apN + 2 * p) ∧
    (rd (Model env) (ap + 2 * UInt64.ofNat p + 1)).toNat = wd env.w (apN + 2 * p + 1) := by
  have hpp : (UInt64.ofNat p).toNat = p := u_ofNat (by omega)
  have h0 := lin ap (UInt64.ofNat p) 2 0 apN p hap hpp (by simp only [UInt64.reduceToNat]; omega)
  have h1 := lin ap (UInt64.ofNat p) 2 1 apN p hap hpp (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.add_zero, UInt64.reduceToNat, Nat.add_zero] at h0 h1
  exact ⟨rd_toNat _ _ h0, rd_toNat _ _ h1⟩

end main

/-- **A family's sum is its placed block's share.** For the family's block placed at `c` (aligned,
its `6 + pv + iv` variables inside `r`), `hiScale` times the block's sum (`Wiring.contrib` of the
family, `r_k` and `r_b` the block's index and bit coordinates) is `famSum` with the absolute index of
each record. -/
theorem famSum_hi (r ρ : List F) (f : Fam) (c : Nat) (hr : 6 + (f.pv + f.iv) ≤ r.length) :
    mul (eqVec (r.drop (6 + (f.pv + f.iv))) (c / 2 ^ (6 + (f.pv + f.iv))))
      (sumTo (fun i => sumTo (fun p => mul (eqVec ((r.drop 6).take (f.pv + f.iv)) (p + 2 ^ f.pv * i))
        (add (runSum (r.take 6) ρ (f.src i p) f.w) (runSum (r.take 6) ρ (f.dst i p) f.w))) f.ports.length) f.n) =
      famSum (r.drop 6) (r.take 6) ρ f (2 ^ f.iv * (c / 2 ^ (6 + (f.pv + f.iv)))) := by
  have hP : f.ports.length ≤ 2 ^ f.pv := le_pow_ceilLog2 _
  have hn : f.n ≤ 2 ^ f.iv := le_pow_ceilLog2 _
  generalize c / 2 ^ (6 + (f.pv + f.iv)) = q
  unfold famSum
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro i hi
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro p hp
  have hl : f.pv + f.iv ≤ (r.drop 6).length := by rw [List.length_drop]; omega
  have hlt : p + 2 ^ f.pv * i < 2 ^ (f.pv + f.iv) := by
    have : 2 ^ f.pv * (i + 1) ≤ 2 ^ f.pv * 2 ^ f.iv := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_add]; rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hidx : p + 2 ^ f.pv * (2 ^ f.iv * q + i) = (p + 2 ^ f.pv * i) + 2 ^ (f.pv + f.iv) * q := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc]; omega
  have ht : ((r.drop 6).take (f.pv + f.iv)).length = f.pv + f.iv := by rw [List.length_take]; omega
  have h1 := eqVec_add_pow ((r.drop 6).take (f.pv + f.iv)) (p + 2 ^ f.pv * i) q
  rw [ht] at h1
  rw [hidx, WiringSumsSplit.eqVec_split _ (f.pv + f.iv) _ hl, h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlt, Nat.zero_add, List.drop_drop]
  field_alg

/-- With both units 32 or 64 bits holding their runs from their first bit, a family's sum is the
witness side's sum and the slot side's sum, each times its run bit weight. In characteristic two. -/
theorem famSum_split (h2 : Char2 F) (R rb ρ : List F) (f : Fam) (B : Nat) (h6 : 6 ≤ ρ.length)
    (hgs : f.gs = 5 ∨ f.gs = 6) (hgd : f.gd = 5 ∨ f.gd = 6) (hw1 : 1 ≤ f.w) (hws : f.w ≤ 2 ^ f.gs)
    (hwd : f.w ≤ 2 ^ f.gd) :
    famSum R rb ρ f B =
      add (mul (unitW rb (ρ.take 6) f.gs f.w) (sumTo (fun i => sumTo (fun p =>
          mul (eqVec R (p + 2 ^ f.pv * (B + i))) (eqVec (ρ.drop f.gs) (f.off p + i * f.stride p)))
            f.ports.length) f.n))
        (mul (unitW rb (ρ.take 6) f.gd f.w) (sumTo (fun i => sumTo (fun p =>
          mul (eqVec R (p + 2 ^ f.pv * (B + i))) (eqVec (ρ.drop f.gd) (f.d0 + i * 2 ^ f.pq + p)))
            f.ports.length) f.n)) := by
  unfold famSum
  rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr; intro i _
  rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr; intro p _
  rw [show f.src i p = (f.off p + i * f.stride p) * 2 ^ f.gs from rfl,
    show f.dst i p = (f.d0 + i * 2 ^ f.pq + p) * 2 ^ f.gd from rfl,
    runSum_unitG h2 rb ρ h6 _ _ _ hgs hw1 hws, runSum_unitG h2 rb ρ h6 _ _ _ hgd hw1 hwd]
  field_alg

/-- `eq` of the index coordinates `6 .. μ` at port `p` of instance index `y`: the port's bits
times the instance's above them. -/
theorem eqR_split {env : Env F} (mu pv zb : UInt64) (hzb : zb.toNat = 6 + pv.toNat) (hv : zb.toNat ≤ mu.toNat)
    (p y : Nat) (hp : p < 2 ^ pv.toNat) :
    eqVec (vec env.x 6 (mu - 6)) (p + 2 ^ pv.toNat * y) =
      mul (eqVec (vec env.x 6 pv) p) (eqVec (vec env.x zb (mu - zb)) y) := by
  have hm6 : (mu - 6).toNat = mu.toNat - 6 := u_sub (by simp only [UInt64.reduceToNat]; omega)
  have hl : pv.toNat ≤ (vec env.x 6 (mu - 6)).length := by rw [vec_length, hm6]; omega
  rw [WiringSumsSplit.eqVec_split _ pv.toNat _ hl, vec_take env.x _ _ pv (by rw [hm6]; omega),
    vec_drop env.x _ _ pv (by rw [hm6]; omega)]
  have h1 := eqVec_add_pow (vec env.x 6 pv) p y
  rw [vec_length] at h1
  rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmb := mu.toNat_lt
  have hz : (6 : UInt64) + pv = zb := by
    apply UInt64.toNat_inj.mp; rw [u_add (by simp only [UInt64.reduceToNat]; omega), hzb]; rfl
  have hs : mu - 6 - pv = mu - zb := by
    apply UInt64.toNat_inj.mp
    rw [u_sub (by rw [hm6]; omega), hm6, u_sub hv, hzb]; omega
  rw [hz, hs]

section famAt

variable {env : Env F}

/-- **A family's compiled value.** `famAt` at family `i`'s record pushes `famSum` of the family
with absolute record indices, the block placed at `c`. Who discharges each hypothesis, in the one
caller `WiringCEval.blockAt_weight`: `Char2 F` (the field is `GF(2^320)`); `WordsOk` (the receiver's
compiled check, `WiringCWordsOk.wordsOk_iff`); `(decode w).ok` (`validate_bounds` and the
placement); `hx`, `hi` (the item number `j` of a family, `j - 6 - c6 - c7 - c8`); `hRT` and `hFT`
(the run table, the unit diagonals and the family tables `evalAt` pushes before the items, through
`blockAt_weight`'s `htab`); `6 ≤ n ≤ 64` and `μ < 64` (`evalAt_weight_eq`'s point and `muOf_eq`);
`hv` (the item's variables `6 + pv + iv` inside `μ`, from `walk_place`). -/
theorem famAt_eq (h2 : Char2 F) (hw : WordsOk env.w) (hok : (decode env.w).ok) (L : List F)
    (tb mu n x c : UInt64) (i : Nat) (hx : x.toNat = i) (hi : i < famN env.w)
    (hRT : RunTab env L tb mu) (hFT : 12 ≤ n.toNat → 12 ≤ mu.toNat → FamTabs env L tb mu)
    (hn6 : 6 ≤ n.toNat) (hn : n.toNat ≤ 64) (hmu : mu.toNat < 64)
    (hv : 6 + ((famAtN env.w i).pv + (famAtN env.w i).iv) ≤ mu.toNat) :
    (famAt (H := Model env) L tb mu n (oFr (Model env) + 8 * x) c : F) =
      famSum (vec env.x 6 (mu - 6)) (vec env.x 0 6) (vec env.x mu n) (famAtN env.w i)
        (2 ^ (famAtN env.w i).iv * (c.toNat / 2 ^ (6 + ((famAtN env.w i).pv + (famAtN env.w i).iv)))) := by
  have hmem : famAtN env.w i ∈ (decode env.w).families := List.mem_of_getElem? (decode_fam env.w i hi)
  obtain ⟨hn0, hpne, hw1, hw64, hgs64, hgd64, hpq64, hsrc, hdst⟩ := hok.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hbv : (decode env.w).bitVars ≤ 64 := hw.1
  obtain ⟨hn32, hP32, hapb⟩ := hw.2.2.2.2.2 i hi
  obtain ⟨hPl, hports⟩ := famAtN_ports (env := env) i
  have hn32' : (famAtN env.w i).n < 2 ^ 32 := hn32
  have hP32' : (famAtN env.w i).ports.length < 2 ^ 32 := by rw [hPl]; exact hP32
  generalize hfd : famAtN env.w i = f at hmem hn0 hpne hw1 hw64 hgs64 hgd64 hpq64 hsrc hdst hPl hports hv hn32' hP32' ⊢
  have r : ∀ e : UInt64, e.toNat < 8 →
      (rd (Model env) (oFr (Model env) + 8 * x + e)).toNat = wd env.w (oFrN env.w + 8 * i + e.toNat) :=
    fun e he => famWord_toNat hw x i hx hi e he
  have r0 : (rd (Model env) (oFr (Model env) + 8 * x)).toNat = f.n := by
    have := r 0 (by decide); simp only [UInt64.add_zero, UInt64.reduceToNat, Nat.add_zero] at this
    rw [this, ← hfd]; rfl
  have r1 : (rd (Model env) (oFr (Model env) + 8 * x + 1)).toNat = f.w := by rw [r 1 (by decide), ← hfd]; rfl
  have r2 : (rd (Model env) (oFr (Model env) + 8 * x + 2)).toNat = f.gs := by rw [r 2 (by decide), ← hfd]; rfl
  have r3 : (rd (Model env) (oFr (Model env) + 8 * x + 3)).toNat = f.gd := by rw [r 3 (by decide), ← hfd]; rfl
  have r4 : (rd (Model env) (oFr (Model env) + 8 * x + 4)).toNat = f.d0 := by rw [r 4 (by decide), ← hfd]; rfl
  have r5 : (rd (Model env) (oFr (Model env) + 8 * x + 5)).toNat = f.pq := by rw [r 5 (by decide), ← hfd]; rfl
  have r6 : (rd (Model env) (oFr (Model env) + 8 * x + 6)).toNat = f.ports.length := by
    rw [r 6 (by decide), hPl]; rfl
  have r7 := r 7 (by decide)
  simp only [UInt64.reduceToNat] at r7
  unfold famAt
  dsimp only
  generalize rd (Model env) (oFr (Model env) + 8 * x) = nI at r0 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 1) = w at r1 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 2) = gs at r2 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 3) = gd at r3 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 4) = d0 at r4 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 5) = pq at r5 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 6) = P at r6 ⊢
  generalize rd (Model env) (oFr (Model env) + 8 * x + 7) = ap at r7 ⊢
  -- the port words
  have hpw : ∀ p, p < f.ports.length →
      (rd (Model env) (ap + 2 * UInt64.ofNat p)).toNat = f.off p ∧
      (rd (Model env) (ap + 2 * UInt64.ofNat p + 1)).toNat = f.stride p := by
    intro p hp
    obtain ⟨a, b⟩ := portWord (env := env) ap _ f.ports.length r7 (by rw [hPl]; exact hapb) p hp
    rw [a, b, (hports p hp).1, (hports p hp).2]; exact ⟨rfl, rfl⟩
  -- the record index variables
  have hpvN : (clog P).toNat = f.pv := by rw [clog_toNat, r6]; rfl
  have hivN : (clog nI).toNat = f.iv := by rw [clog_toNat, r0]; rfl
  generalize clog P = pv at hpvN ⊢
  generalize clog nI = iv at hivN ⊢
  have hzbN : (6 + pv).toNat = 6 + f.pv := by rw [u_add (by simp only [UInt64.reduceToNat]; omega), hpvN]; rfl
  generalize 6 + pv = zb at hzbN ⊢
  have hP2 : f.ports.length ≤ 2 ^ f.pv := le_pow_ceilLog2 _
  have hn2 : f.n ≤ 2 ^ f.iv := le_pow_ceilLog2 _
  have hvarN : (zb + iv).toNat = 6 + (f.pv + f.iv) := by rw [u_add (by omega), hzbN, hivN]; omega
  have hqlt : c.toNat / 2 ^ (6 + (f.pv + f.iv)) < 2 ^ (58 - f.pv - f.iv) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le c.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hBN : ((c >>> (zb + iv)) <<< iv).toNat = 2 ^ f.iv * (c.toNat / 2 ^ (6 + (f.pv + f.iv))) := by
    rw [UInt64.toNat_shiftLeft, hivN, Nat.mod_eq_of_lt (show f.iv < 64 by omega), u_shr _ _ (by omega), hvarN,
      Nat.shiftLeft_eq, Nat.mul_comm]
    apply Nat.mod_eq_of_lt
    calc 2 ^ f.iv * (c.toNat / 2 ^ (6 + (f.pv + f.iv))) < 2 ^ f.iv * 2 ^ (58 - f.pv - f.iv) :=
          Nat.mul_lt_mul_of_pos_left hqlt (Nat.two_pow_pos _)
      _ ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  generalize (c >>> (zb + iv)) <<< iv = B at hBN ⊢
  rw [← hBN]
  -- the family's sizes and the block
  have hpv32 : f.pv ≤ 32 := ceilLog2_le' _ _ (by omega)
  have hiv32 : f.iv ≤ 32 := ceilLog2_le' _ _ (by omega)
  have hBal : B.toNat % 2 ^ f.iv = 0 := by rw [hBN]; exact Nat.mul_mod_right _ _
  have hpvB : (B.toNat + f.n) * 2 ^ f.pv ≤ 2 ^ 59 := by
    have hq1 : c.toNat / 2 ^ (6 + (f.pv + f.iv)) + 1 ≤ 2 ^ (58 - f.pv - f.iv) := hqlt
    have h1 : (B.toNat + f.n) * 2 ^ f.pv ≤ 2 ^ f.iv * (c.toNat / 2 ^ (6 + (f.pv + f.iv)) + 1) * 2 ^ f.pv := by
      apply Nat.mul_le_mul_right; rw [hBN, Nat.mul_add, Nat.mul_one]; omega
    have h2 : 2 ^ f.iv * (c.toNat / 2 ^ (6 + (f.pv + f.iv)) + 1) * 2 ^ f.pv ≤
        2 ^ f.iv * 2 ^ (58 - f.pv - f.iv) * 2 ^ f.pv :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq1)
    have h3 : 2 ^ f.iv * 2 ^ (58 - f.pv - f.iv) * 2 ^ f.pv = 2 ^ 58 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h4 : (2 : Nat) ^ 58 ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hbv64 : 2 ^ (decode env.w).bitVars ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hbv
  have hBn : B.toNat + f.n ≤ (B.toNat + f.n) * 2 ^ f.pv := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  -- an index of the family's records
  have hidx : ∀ i' p, i' < f.n → p < f.ports.length →
      (UInt64.ofNat p + (B + UInt64.ofNat i') <<< pv).toNat = p + 2 ^ f.pv * (B.toNat + i') := by
    intro i' p hi' hp
    have hi64 : (UInt64.ofNat i').toNat = i' := u_ofNat (by omega)
    have hp64 : (UInt64.ofNat p).toNat = p := u_ofNat (by omega)
    have hl : (B.toNat + i') * 2 ^ f.pv ≤ (B.toNat + f.n) * 2 ^ f.pv := Nat.mul_le_mul_right _ (by omega)
    have hs : ((B + UInt64.ofNat i') <<< pv).toNat = (B.toNat + i') * 2 ^ f.pv := by
      rw [UInt64.toNat_shiftLeft, hpvN, Nat.mod_eq_of_lt (show f.pv < 64 by omega), u_add (by rw [hi64]; omega),
        hi64, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have h1 := Nat.mul_le_mul_right (2 ^ f.pv) (show B.toNat + i' + 1 ≤ B.toNat + f.n by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [u_add (by rw [hs, hp64]; omega), hs, hp64, Nat.mul_comm]
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hn12, hmu12⟩, hgs56⟩, hgd56⟩, hw1'⟩, hwgs⟩, hwgd⟩, -⟩ := hcond
    have hn12' : 12 ≤ n.toNat := UInt64.le_iff_toNat_le.1 hn12
    have hmu12' : 12 ≤ mu.toNat := UInt64.le_iff_toNat_le.1 hmu12
    have FT := hFT hn12' hmu12'
    have hgsN : f.gs = 5 ∨ f.gs = 6 := by rw [← r2]; rcases hgs56 with h | h <;> rw [h] <;> simp
    have hgdN : f.gd = 5 ∨ f.gd = 6 := by rw [← r3]; rcases hgd56 with h | h <;> rw [h] <;> simp
    have hws : f.w ≤ 2 ^ f.gs := by
      have := UInt64.le_iff_toNat_le.1 hwgs; rwa [pow2_toNat _ (by rw [r2]; omega), r1, r2] at this
    have hwd : f.w ≤ 2 ^ f.gd := by
      have := UInt64.le_iff_toNat_le.1 hwgd; rwa [pow2_toNat _ (by rw [r3]; omega), r1, r3] at this
    rw [add_def, mul_def, mul_def, unitBits_eq FT.tabs gs w (by rw [r1]; exact hw1) (by rw [r1]; exact hw64),
      unitBits_eq FT.tabs gd w (by rw [r1]; exact hw1) (by rw [r1]; exact hw64), r1, r2, r3,
      famSum_split h2 _ _ _ f B.toNat (by rw [vec_length]; omega) hgsN hgdN hw1 hws hwd, rho_take mu n hn6]
    congr 2
    · -- the witness side, port by port
      have hq := bcast_eq (env := env) h2 mu zb iv nI B (by rw [hzbN, hivN]; omega) hmu
        (by rw [hivN]; exact hBal) (by rw [r0, hivN]; exact hn2)
      rw [sumEq_eq, r6, sumTo_comm_local]
      apply sumTo_congr; intro p hp
      have hp64 : (UInt64.ofNat p).toNat = p := u_ofNat (by omega)
      obtain ⟨hoff, hst⟩ := hpw p hp
      have hsrcp := hsrc p hp
      have hX32 : (f.off p + (f.n - 1) * f.stride p) * 32 ≤ (f.off p + (f.n - 1) * f.stride p) * 2 ^ f.gs :=
        Nat.mul_le_mul_left _ (by rcases hgsN with h | h <;> rw [h] <;> decide)
      have hsx : f.src (f.n - 1) p = (f.off p + (f.n - 1) * f.stride p) * 2 ^ f.gs := rfl
      rw [famPort_eq h2 _ tb mu n gs zb nI B _ _ _ _ _ hq FT.at (by have := FT.len; omega) hmu
        (by rw [hzbN]; omega) (by rw [r2]; omega) hn (by rw [r0]; omega)
        (by rw [hoff, hst, r0]; omega) (by rw [r0]; exact hn32'), r0, hp64, ← sumTo_mul_right_local]
      apply sumTo_congr; intro i' hi'
      rw [← hpvN, eqR_split mu pv zb (by rw [hzbN, hpvN]) (by rw [hzbN]; omega) p _ (by rw [hpvN]; omega),
        hoff, hst, ← r2, vec_drop env.x mu n gs (by rw [r2]; omega)]
      field_alg
    · -- the slot side, instance by instance
      have hgdn : gd.toNat + 6 ≤ n.toNat := by rw [r3]; omega
      have hdx : f.dst (f.n - 1) (f.ports.length - 1) = (f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1)) * 2 ^ f.gd :=
        rfl
      have hX32 : (f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1)) * 32 ≤
          (f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1)) * 2 ^ f.gd :=
        Nat.mul_le_mul_left _ (by rcases hgdN with h | h <;> rw [h] <;> decide)
      have hslot : ∀ td : UInt64, (∀ j, j < 4160 → L.getD (td.toNat + j) (CommRingOps.zero : F) =
          diag (vec env.x 6 6) (vec env.x (mu + gd) 6) (j / 65) (j % 65)) → td.toNat + 4160 < 2 ^ 64 →
          (loop nI (fun acc i => bandAbs (H := Model env) L td 6 (mu - 6) (mu + gd) (n - gd) ((B + i) <<< pv)
            (d0 + (i <<< pq)) P acc) 0 (WiringC.zero : Model env) : F) =
          sumTo (fun i => sumTo (fun p => mul (eqVec (vec env.x 6 (mu - 6)) (p + 2 ^ f.pv * (B.toNat + i)))
            (eqVec ((vec env.x mu n).drop f.gd) (f.d0 + i * 2 ^ f.pq + p))) f.ports.length) f.n := by
        intro td hT htd
        rw [slot_eq h2 L td mu n gd nI B pv d0 pq P hT htd hmu12' hgdn (by rw [hpvN]; omega) (by rw [r5]; omega)
          (by rw [r0, r6, hpvN]; omega) (by rw [r4, r0, r5, r6]; omega), r0, r6, hpvN, r4, r5, ← r3,
          vec_drop env.x mu n gd (by omega)]
        apply sumTo_congr; intro i' _
        apply sumTo_congr; intro p _
        rw [Nat.mul_comm (B.toNat + i'), Nat.add_comm _ p]
      have hT := FT.tabs
      have hLn := FT.len
      rcases hgdN with h5 | h6
      · have hgd5 : gd = 5 := UInt64.toNat_inj.mp (by rw [r3, h5]; rfl)
        subst hgd5
        rw [ite_eq_right_of_not' (by decide)]
        exact hslot _ (fun j hj => Tabs.diag2 hT j hj)
          (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega)
      · have hgd6 : gd = 6 := UInt64.toNat_inj.mp (by rw [r3, h6]; rfl)
        subst hgd6
        rw [ite_eq_left_of (by decide)]
        exact hslot _ (fun j hj => Tabs.diag1 hT j hj)
          (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega)
  · -- copy by copy, from the run table
    obtain ⟨t, pre, htb, hL, hLe⟩ := hRT
    subst hLe
    simp only [List.length_append, tableList_length] at hL
    unfold famSum
    rw [sum_eq, r0]
    apply sumTo_congr; intro i' hi'
    rw [sum_eq, r6]
    apply sumTo_congr; intro p hp
    have hi64 : (UInt64.ofNat i').toNat = i' := u_ofNat (by omega)
    have hp64 : (UInt64.ofNat p).toNat = p := u_ofNat (by omega)
    obtain ⟨hoff, hst⟩ := hpw p hp
    -- the two positions
    have hsx : f.src (f.n - 1) p = (f.off p + (f.n - 1) * f.stride p) * 2 ^ f.gs := rfl
    have hsrcp := hsrc p hp
    have hX1 : f.off p + i' * f.stride p ≤ f.off p + (f.n - 1) * f.stride p :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have hX2 : (f.off p + i' * f.stride p) * 2 ^ f.gs ≤ (f.off p + (f.n - 1) * f.stride p) * 2 ^ f.gs :=
      Nat.mul_le_mul_right _ hX1
    have hX3 : f.off p + i' * f.stride p ≤ (f.off p + i' * f.stride p) * 2 ^ f.gs :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hsrc_u : ((rd (Model env) (ap + 2 * UInt64.ofNat p) + UInt64.ofNat i' * rd (Model env) (ap + 2 * UInt64.ofNat p + 1))
        <<< gs).toNat = f.src i' p := by
      have hm : (UInt64.ofNat i' * rd (Model env) (ap + 2 * UInt64.ofNat p + 1)).toNat = i' * f.stride p := by
        rw [u_mul (by rw [hi64, hst]; omega), hi64, hst]
      have ha : (rd (Model env) (ap + 2 * UInt64.ofNat p) + UInt64.ofNat i' * rd (Model env) (ap + 2 * UInt64.ofNat p + 1)).toNat =
          f.off p + i' * f.stride p := by rw [u_add (by rw [hoff, hm]; omega), hoff, hm]
      rw [UInt64.toNat_shiftLeft, r2, Nat.mod_eq_of_lt (show f.gs < 64 by omega), ha, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hdx : f.dst (f.n - 1) (f.ports.length - 1) =
        (f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1)) * 2 ^ f.gd := rfl
    have hY1 : f.d0 + i' * 2 ^ f.pq + p ≤ f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) (by omega)
    have hY2 : (f.d0 + i' * 2 ^ f.pq + p) * 2 ^ f.gd ≤ (f.d0 + (f.n - 1) * 2 ^ f.pq + (f.ports.length - 1)) * 2 ^ f.gd :=
      Nat.mul_le_mul_right _ hY1
    have hY3 : f.d0 + i' * 2 ^ f.pq + p ≤ (f.d0 + i' * 2 ^ f.pq + p) * 2 ^ f.gd :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hY4 : i' * 2 ^ f.pq ≤ f.d0 + i' * 2 ^ f.pq + p := by omega
    have hdst_u : ((d0 + (UInt64.ofNat i' <<< pq) + UInt64.ofNat p) <<< gd).toNat = f.dst i' p := by
      have hs : (UInt64.ofNat i' <<< pq).toNat = i' * 2 ^ f.pq := by
        rw [UInt64.toNat_shiftLeft, r5, Nat.mod_eq_of_lt (show f.pq < 64 by omega), hi64, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have ha : (d0 + (UInt64.ofNat i' <<< pq) + UInt64.ofNat p).toNat = f.d0 + i' * 2 ^ f.pq + p := by
        rw [u_add (by rw [u_add (by rw [r4, hs]; omega), r4, hs, hp64]; omega), u_add (by rw [r4, hs]; omega), r4, hs, hp64]
      rw [UInt64.toNat_shiftLeft, r3, Nat.mod_eq_of_lt (show f.gd < 64 by omega), ha, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [mulz_def, runAt_eq _ t pre tb mu n _ w htb (by omega) hn6 (by rw [r1]; exact hw1) (by rw [r1]; exact hw64),
      runAt_eq _ t pre tb mu n _ w htb (by omega) hn6 (by rw [r1]; exact hw1) (by rw [r1]; exact hw64),
      zero_def, zero_add, eq_def, hidx i' p hi' hp, hsrc_u, hdst_u, r1]
    exact mul_comm _ _

end famAt

#assert_std_axioms bandAbs_eq eqPre_eq famPort_eq slot_eq famSum_hi famAt_eq

end Dsig.Verifier.WiringCFam
