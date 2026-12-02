import Hfhss.Tactics
import Hfhss.Riesel61
import Hfhss.AuthenticatedShares
import Hfhss.ErasureHonestModel

/-!
# Verifiable 3-Custodian `DPF`/`DCF` Splines & `B61Ext5` SPDZ MAC Soundness

Standalone mechanization of:
1. Exact 1-corruption modular mask bijection `(x + r) mod M` on `Fin M`, together with
   non-vacuity falsifiers `#counterexample rejects_dealer_seeing_hatx_leaks_x` and
   `#counterexample rejects_colluding_evaluators_unmask` establishing the exact 1-corrupt-custodian bound.
2. Exact cyclic `DPF`-shifted LUT evaluation identity
   `∑_{i : Fin K} dpf(i) * T[(i + hat_x) mod K] = T[x]` over any `LawfulCommRing`.
3. SPDZ MAC check over the quintic extension field `Fp61Ext5 = GF(p61)[X]/(X^5 - X - 5)`
   (`ErasureHonestModel.fp61Ext5Field`, `p61^5` elements). With MAC key `K + D`, where the
   adversary knows `K` and the honest share `D` is uniform, an additive error `valErr` on the
   opened value and `macErr` on the MAC shares passes the check iff
   `macErr - (K + D) * valErr = 0`. For `valErr ≠ 0` at most one `D` of `p61^5` accepts
   (`b61Ext5_spdz_mac_forgery_bound`, probability `≤ 1 / p61^5 < 1 / 2^304`); every `D` is hit by
   some `macErr` (`b61Ext5_spdz_mac_forgery_attained`); a MAC-only error is rejected by every key
   (`b61Ext5_spdz_mac_only_error_rejected`).
-/

namespace Hfhss.VerifiableDcfSpline

/-- Elaboration-time `#counterexample` audit gate: verifies a falsifier/counterexample theorem exists,
    is non-trivial (not `True` or reflexive `a = a`), and depends ONLY on standard Lean kernel
    axioms (`propext`, `Quot.sound`, `Classical.choice`) transitively (rejecting transitive
    `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms). -/
elab "#counterexample " id:ident : command => do
  let declName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  Hfhss.checkFalsifier id declName

/-! ## 1. Exact 1-Corruption Mask Bijection & Privacy Threshold Falsifiers -/

theorem neZero_pos (M : Nat) [inst : NeZero M] : 0 < M :=
  Nat.pos_of_ne_zero inst.out

def addMod (M : Nat) [NeZero M] (a b : Fin M) : Fin M :=
  ⟨(a.val + b.val) % M, Nat.mod_lt _ (neZero_pos M)⟩

def subMod (M : Nat) [NeZero M] (a b : Fin M) : Fin M :=
  ⟨(a.val + M - b.val) % M, Nat.mod_lt _ (neZero_pos M)⟩

def negMod (M : Nat) [NeZero M] (r : Fin M) : Fin M :=
  ⟨(M - r.val) % M, Nat.mod_lt _ (neZero_pos M)⟩

theorem addMod_comm (M : Nat) [NeZero M] (a b : Fin M) :
    addMod M a b = addMod M b a := by
  apply Fin.ext; dsimp [addMod]; rw [Nat.add_comm]

theorem addMod_assoc (M : Nat) [NeZero M] (a b c : Fin M) :
    addMod M (addMod M a b) c = addMod M a (addMod M b c) := by
  apply Fin.ext
  dsimp [addMod]
  calc
    ((a.val + b.val) % M + c.val) % M
      = ((a.val + b.val) % M + c.val % M) % M := by rw [Nat.mod_eq_of_lt c.isLt]
    _ = ((a.val + b.val) + c.val) % M := by rw [← Nat.add_mod]
    _ = (a.val + (b.val + c.val)) % M := by rw [Nat.add_assoc]
    _ = (a.val % M + (b.val + c.val) % M) % M := by rw [Nat.add_mod]
    _ = (a.val + (b.val + c.val) % M) % M := by rw [Nat.mod_eq_of_lt a.isLt]

theorem subMod_addMod_cancel_left (M : Nat) [NeZero M] (x r : Fin M) :
    subMod M (addMod M x r) x = r := by
  apply Fin.ext
  dsimp [subMod, addMod]
  have hx : x.val < M := x.isLt
  have hr : r.val < M := r.isLt
  by_cases hlt : x.val + r.val < M
  · have hm : (x.val + r.val) % M = x.val + r.val := Nat.mod_eq_of_lt hlt
    have hsub : (x.val + r.val) + M - x.val = r.val + M := by omega
    rw [hm, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hrem_lt : x.val + r.val - M < M := by omega
    have hsplit : x.val + r.val = (x.val + r.val - M) + M := by omega
    have hm : (x.val + r.val) % M = x.val + r.val - M := by
      calc
        (x.val + r.val) % M = ((x.val + r.val - M) + M) % M := congrArg (· % M) hsplit
        _ = (x.val + r.val - M) % M := Nat.add_mod_right _ _
        _ = x.val + r.val - M := Nat.mod_eq_of_lt hrem_lt
    have hsub : (x.val + r.val - M) + M - x.val = r.val := by omega
    rw [hm, hsub, Nat.mod_eq_of_lt hr]

theorem subMod_addMod_cancel_right (M : Nat) [NeZero M] (x r : Fin M) :
    subMod M (addMod M x r) r = x := by
  rw [addMod_comm M x r]
  exact subMod_addMod_cancel_left M r x

theorem addMod_subMod_cancel (M : Nat) [NeZero M] (x hat_x : Fin M) :
    addMod M x (subMod M hat_x x) = hat_x := by
  apply Fin.ext
  dsimp [addMod, subMod]
  have hx : x.val < M := x.isLt
  have hh : hat_x.val < M := hat_x.isLt
  by_cases hle : x.val ≤ hat_x.val
  · have hlt : hat_x.val - x.val < M := by omega
    have hsplit : hat_x.val + M - x.val = (hat_x.val - x.val) + M := by omega
    have hm : (hat_x.val + M - x.val) % M = hat_x.val - x.val := by
      calc
        (hat_x.val + M - x.val) % M = ((hat_x.val - x.val) + M) % M := congrArg (· % M) hsplit
        _ = (hat_x.val - x.val) % M := Nat.add_mod_right _ _
        _ = hat_x.val - x.val := Nat.mod_eq_of_lt hlt
    have hadd : x.val + (hat_x.val - x.val) = hat_x.val := by omega
    rw [hm, hadd, Nat.mod_eq_of_lt hh]
  · have hlt : hat_x.val + M - x.val < M := by omega
    have hm : (hat_x.val + M - x.val) % M = hat_x.val + M - x.val := Nat.mod_eq_of_lt hlt
    have hadd : x.val + (hat_x.val + M - x.val) = hat_x.val + M := by omega
    rw [hm, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hh]

/-- Exact 1-corruption mask bijection: for every secret `x` and transcript `hat_x`, there exists
    a unique mask `r : Fin M` with `(x + r) mod M = hat_x`. -/
theorem mask_bijection_unique (M : Nat) [NeZero M] (x hat_x : Fin M) :
    ∃ r : Fin M, addMod M x r = hat_x ∧ ∀ r' : Fin M, addMod M x r' = hat_x → r' = r := by
  refine ⟨subMod M hat_x x, addMod_subMod_cancel M x hat_x, ?_⟩
  intro r' hr'
  rw [← hr', subMod_addMod_cancel_left M x r']

/-- Falsifier 1: if an evaluator sends `hat_x = (x + r) mod M` back to Dealer `c` (who knows `r`),
    Dealer `c` deterministically recovers `x` and distinguishes any `x0 ≠ x1`. -/
theorem rejects_dealer_seeing_hatx_leaks_x (M : Nat) [NeZero M] (x0 x1 r : Fin M) (hne : x0 ≠ x1) :
    subMod M (addMod M x0 r) r = x0 ∧
    subMod M (addMod M x1 r) r = x1 ∧
    addMod M x0 r ≠ addMod M x1 r := by
  refine ⟨subMod_addMod_cancel_right M x0 r, subMod_addMod_cancel_right M x1 r, ?_⟩
  intro heq
  have h0 := subMod_addMod_cancel_right M x0 r
  have h1 := subMod_addMod_cancel_right M x1 r
  rw [heq] at h0
  exact hne (h0.symm.trans h1)

#counterexample rejects_dealer_seeing_hatx_leaks_x

/-- Falsifier 2: if both Evaluators `EvalA` and `EvalB` collude (combining `(rA, rB)` or `-r`
    from DPF keys with `hat_x`), they unmask `x = (xc + xA + xB) mod M`. -/
theorem rejects_colluding_evaluators_unmask (M : Nat) [NeZero M]
    (xc xA xB rc rA rB : Fin M) :
    let x := addMod M (addMod M xc xA) xB
    let r := addMod M (addMod M rc rA) rB
    let hat_x := addMod M x r
    subMod M hat_x (addMod M rA rB) = addMod M x rc ∧
    addMod M (negMod M r) hat_x = x := by
  dsimp
  constructor
  · rw [addMod_assoc M rc rA rB, ← addMod_assoc M (addMod M (addMod M xc xA) xB) rc (addMod M rA rB)]
    exact subMod_addMod_cancel_right M (addMod M (addMod M (addMod M xc xA) xB) rc) (addMod M rA rB)
  · apply Fin.ext
    dsimp [addMod, negMod]
    let x := addMod M (addMod M xc xA) xB
    let r := addMod M (addMod M rc rA) rB
    change ((M - r.val) % M + (x.val + r.val) % M) % M = x.val
    rw [← Nat.add_mod]
    have hr : r.val < M := r.isLt
    have hx : x.val < M := x.isLt
    have hsum : (M - r.val) + (x.val + r.val) = x.val + M := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

#counterexample rejects_colluding_evaluators_unmask

/-! ## 2. Exact Cyclic `DPF`-Shifted LUT Identity over Any `LawfulCommRing` -/

class LawfulCommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

instance : LawfulCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

theorem LawfulCommRing.zero_mul {R : Type u} [inst : LawfulCommRing R] (a : R) :
    inst.mul inst.zero a = inst.zero := by
  have h1 : inst.add (inst.mul inst.zero a) (inst.mul inst.zero a) = inst.mul inst.zero a := by
    calc
      inst.add (inst.mul inst.zero a) (inst.mul inst.zero a)
        = inst.mul (inst.add inst.zero inst.zero) a := (inst.right_distrib inst.zero inst.zero a).symm
      _ = inst.mul inst.zero a := by rw [inst.zero_add]
  calc
    inst.mul inst.zero a
      = inst.add (inst.neg (inst.mul inst.zero a))
          (inst.add (inst.mul inst.zero a) (inst.mul inst.zero a)) := by
          rw [← inst.add_assoc, inst.add_left_neg, inst.zero_add]
    _ = inst.add (inst.neg (inst.mul inst.zero a)) (inst.mul inst.zero a) := by rw [h1]
    _ = inst.zero := inst.add_left_neg _

def finSum {R : Type u} [inst : LawfulCommRing R] : (K : Nat) → (Fin K → R) → R
  | 0, _ => inst.zero
  | k + 1, f =>
      inst.add (finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

def dpfUnit {R : Type u} [inst : LawfulCommRing R] (K : Nat) (alpha i : Fin K) : R :=
  if i = alpha then inst.one else inst.zero

theorem dpfUnit_eq_one {R : Type u} [inst : LawfulCommRing R] {K : Nat} {a i : Fin K} (h : i = a) :
    dpfUnit K a i = inst.one := by subst h; simp [dpfUnit]

theorem dpfUnit_eq_zero {R : Type u} [inst : LawfulCommRing R] {K : Nat} {a i : Fin K} (h : i ≠ a) :
    dpfUnit K a i = inst.zero := by simp [dpfUnit, h]

theorem finSum_const_zero {R : Type u} [inst : LawfulCommRing R] :
    ∀ K : Nat, finSum K (fun _ : Fin K => inst.zero) = inst.zero
  | 0 => rfl
  | k + 1 => by dsimp [finSum]; rw [finSum_const_zero k, inst.add_zero]

theorem finSum_dpfUnit_mul {R : Type u} [inst : LawfulCommRing R] :
    ∀ (K : Nat) (alpha : Fin K) (g : Fin K → R),
      finSum K (fun i => inst.mul (dpfUnit K alpha i) (g i)) = g alpha
  | 0, alpha, _ => Fin.elim0 alpha
  | k + 1, alpha, g => by
    dsimp [finSum]
    by_cases hk : alpha.val = k
    · have halpha : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = alpha := Fin.ext hk.symm
      have hprefix : (fun i : Fin k => inst.mul (dpfUnit (k + 1) alpha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = (fun _ => inst.zero) := by
        funext i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ alpha := by
          intro heq
          have hv : i.val = alpha.val := congrArg Fin.val heq
          have hi : i.val < k := i.isLt
          omega
        rw [dpfUnit_eq_zero hne, LawfulCommRing.zero_mul]
      rw [hprefix, finSum_const_zero k, halpha, dpfUnit_eq_one rfl, inst.one_mul, inst.zero_add]
    · have hlt : alpha.val < k := by have := alpha.isLt; omega
      let alpha' : Fin k := ⟨alpha.val, hlt⟩
      have hlast_ne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ alpha := by
        intro heq; exact hk (congrArg Fin.val heq).symm
      have hprefix : (fun i : Fin k => inst.mul (dpfUnit (k + 1) alpha ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
          (fun i : Fin k => inst.mul (dpfUnit k alpha' i) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
        funext i
        by_cases hi : i = alpha'
        · have hv : i.val = alpha.val := congrArg Fin.val hi
          have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = alpha := Fin.ext hv
          rw [dpfUnit_eq_one hi', dpfUnit_eq_one hi]
        · have hi' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ alpha := by
            intro heq
            have hv : i.val = alpha.val := congrArg (fun j : Fin (k + 1) => j.val) heq
            exact hi (Fin.ext hv)
          rw [dpfUnit_eq_zero hi', dpfUnit_eq_zero hi]
      rw [hprefix, finSum_dpfUnit_mul k alpha' (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      have ha_eq : (⟨alpha'.val, Nat.lt_succ_of_lt alpha'.isLt⟩ : Fin (k + 1)) = alpha := Fin.ext rfl
      rw [ha_eq, dpfUnit_eq_zero hlast_ne, LawfulCommRing.zero_mul, inst.add_zero]

/-- Exact cyclic `DPF`-shifted LUT evaluation identity over any `LawfulCommRing`:
    when `hat_x = (x + r) mod K` and `dpf(i) = 1[i = (-r) mod K]`,
    `∑_{i : Fin K} dpf(i) * T[(i + hat_x) mod K] = T[x]`. -/
theorem cyclic_dpf_shifted_lut_identity {R : Type u} [inst : LawfulCommRing R]
    (K : Nat) [NeZero K] (T : Fin K → R) (x r : Fin K) :
    let hat_x := addMod K x r
    let alpha := negMod K r
    finSum K (fun i => inst.mul (dpfUnit K alpha i) (T (addMod K i hat_x))) = T x := by
  dsimp
  rw [finSum_dpfUnit_mul K (negMod K r) (fun i => T (addMod K i (addMod K x r)))]
  have hidx : addMod K (negMod K r) (addMod K x r) = x := by
    apply Fin.ext
    dsimp [addMod, negMod]
    rw [← Nat.add_mod]
    have hr : r.val < K := r.isLt
    have hx : x.val < K := x.isLt
    have hsum : (K - r.val) + (x.val + r.val) = x.val + K := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [hidx]

/-! ## 3. SPDZ MAC forgery over `Fp61Ext5` (`≤ 1 / p61^5 < 1 / 2^304`) -/

section Ext5Mac

open Hfhss.ErasureHonestModel

set_option exponentiation.threshold 512

/-- Acceptance predicate of the SPDZ MAC check as a function of the honest key share
    `D = ofFinExt5 i`: the residual `ext5StateMacResidual K valErr macErr D
    = macErr - (K + D) * valErr` vanishes. -/
def b61Ext5MacAccepts (K valErr macErr : Fp61Ext5) : Fin (p61 ^ 5) → Bool :=
  fun i => ext5StateMacResidual K valErr macErr (ofFinExt5 i) == zeroFp61Ext5

/-- **SPDZ MAC forgery bound over `Fp61Ext5`.** The MAC key is `K + D`: `K` is the sum of the
    corrupt parties' key shares, `D` the honest share, uniform over the `p61^5` field elements and
    indexed by `ofFinExt5`. The adversary fixes, independently of `D`, an additive error
    `valErr ≠ 0` on the opened value and any additive error `macErr` on the MAC shares. The check
    accepts iff `macErr - (K + D) * valErr = 0`. Then
    1. at most one `D` accepts;
    2. the acceptance probability over uniform `D` is `≤ 1 / p61^5`;
    3. it is `< 1 / 2^304`. -/
theorem b61Ext5_spdz_mac_forgery_bound (K valErr macErr : Fp61Ext5)
    (hval : valErr ≠ fp61Ext5Field.zero) :
    finCount (p61 ^ 5) (b61Ext5MacAccepts K valErr macErr) ≤ 1 ∧
    RatProb.le (finUniformProb (p61 ^ 5) (Nat.pow_pos p61_pos) (b61Ext5MacAccepts K valErr macErr))
      ⟨1, p61 ^ 5, Nat.pow_pos p61_pos⟩ ∧
    RatProb.lt (finUniformProb (p61 ^ 5) (Nat.pow_pos p61_pos) (b61Ext5MacAccepts K valErr macErr))
      ⟨1, 2 ^ 304, Nat.two_pow_pos 304⟩ := by
  have hle1 : finCount (p61 ^ 5) (b61Ext5MacAccepts K valErr macErr) ≤ 1 :=
    ext5_mac_forgery_le_one K valErr macErr hval
  have hgt : 2 ^ 304 < p61 ^ 5 := p61_pow5_gt_2_pow_304.1
  have hpos : 0 < p61 ^ 5 := Nat.pow_pos p61_pos
  refine ⟨hle1, ?_, ?_⟩
  · unfold finUniformProb RatProb.le
    dsimp only
    exact Nat.mul_le_mul_right (p61 ^ 5) hle1
  · unfold finUniformProb RatProb.lt
    dsimp only
    have hmul : finCount (p61 ^ 5) (b61Ext5MacAccepts K valErr macErr) * 2 ^ 304 ≤ 1 * 2 ^ 304 :=
      Nat.mul_le_mul_right (2 ^ 304) hle1
    omega

/-- **The bound is attained.** For every known key part `K`, value error `valErr` and honest key
    share `D`, the MAC error `macErr = (K + D) * valErr` passes the check at that `D`: an adversary
    that guesses `D` forges, so for `valErr ≠ 0` exactly the guessed key accepts. -/
theorem b61Ext5_spdz_mac_forgery_attained (K valErr D : Fp61Ext5) :
    ext5StateMacResidual K valErr (mulFp61Ext5 (addFp61Ext5 K D) valErr) D = fp61Ext5Field.zero :=
  FinFieldSpec.forgery_with_known_key fp61Ext5Field K valErr D

/-- **MAC-only error.** With the opened value unchanged (`valErr = 0`) and a non-zero MAC error,
    the residual is `macErr ≠ 0` for every honest key share `D`: no key accepts. -/
theorem b61Ext5_spdz_mac_only_error_rejected (K macErr D : Fp61Ext5)
    (hmac : macErr ≠ fp61Ext5Field.zero) :
    ext5StateMacResidual K fp61Ext5Field.zero macErr D ≠ fp61Ext5Field.zero :=
  FinFieldSpec.mac_only_error_rejected fp61Ext5Field K macErr D hmac

end Ext5Mac

/-- info: 'Hfhss.VerifiableDcfSpline.mask_bijection_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mask_bijection_unique

/-- info: 'Hfhss.VerifiableDcfSpline.rejects_dealer_seeing_hatx_leaks_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rejects_dealer_seeing_hatx_leaks_x

/-- info: 'Hfhss.VerifiableDcfSpline.rejects_colluding_evaluators_unmask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rejects_colluding_evaluators_unmask

/-- info: 'Hfhss.VerifiableDcfSpline.cyclic_dpf_shifted_lut_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cyclic_dpf_shifted_lut_identity

/-- info: 'Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b61Ext5_spdz_mac_forgery_bound

/-- info: 'Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_forgery_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b61Ext5_spdz_mac_forgery_attained

/--
info: 'Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_only_error_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms b61Ext5_spdz_mac_only_error_rejected

#audit_hfhss_theorem b61Ext5_spdz_mac_forgery_bound
#audit_hfhss_theorem b61Ext5_spdz_mac_forgery_attained
#audit_hfhss_theorem b61Ext5_spdz_mac_only_error_rejected

end Hfhss.VerifiableDcfSpline
