import Dsig.Piop.Ext5Field
import Dsig.Crypto.OuterWrap
import Dsig.Tactics.AxiomAudit

/-!
# `Dsig.DarkCoord.CollabProverPrivacy` — Per-Round View Hiding & Active-Custodian Soundness for Collaborative Proving

Mechanizes the active-custodian security upgrades in `crates/dsig-dark-coord/src/{committee.rs, proof.rs}`
over `Ext5 = Fp61[X] / (X^5 - X - 5)`:

1. **304-Bit Active Soundness of Replicated `Ext5` Dot-Product Verification (`verified_dot_ext5`)**:
   - `replicated_dot_check_exact_residual`:
     `χ * (<a, b> + e_z) + (<u, b> + e_w) - <χ * a + u, b> = χ * e_z + e_w`
     (so `check` depends ONLY on the deviating custodian's own injected errors `(e_z, e_w)` and
     public `χ`, revealing zero bits about honest peers' private vectors `(a, b)`).
   - `replicated_dot_check_sound`: over the integral domain `Ext5` (`|Ext5| = p61^5 > 2^304`),
     any nonzero error `e_z ≠ 0` passes for at most `1` challenge `χ ∈ S` (`< 2^-304`).
2. **Per-Round Information-Theoretic View Hiding**:
   - `replicated_dot_check_view_hiding`: for any secret input vector `a ∈ Ext5^m`, public challenge
     `χ`, and observed masked opening `d ∈ Ext5^m`, the map `u ↦ χ * a + u` is an explicit bijection
     on `Ext5^m` (inverse `d ↦ d - χ * a`), so `d` has identical distribution for all private
     witnesses `a, a'`.
   - `zero_sum_mask_view_hiding`: in a 3-party zero-sum masked opening `(v_1 + R_1 - R_2, v_2 + R_2 - R_0)`,
     any two honest share pairs `(v_1, v_2)` and `(v_1', v_2')` with the same public sum
     `v_1 + v_2 = v_1' + v_2'` map bijectively on the hidden pairwise tape `R_2` to the exact same
     observed messages.
3. **Replicated View-Comparison Catch (`view_comparison_catches_single_deviator`)**:
   - With at most 1 deviating custodian `corrupt : Fin 3` and no hash collision on the finite
     observed transcript (`¬ HasHashCollision H (viewCompareTrace recv own)` — never assuming
     provably-`False` global injectivity of a compressing hash!), any tampered forwarded share
     either triggers a view-comparison mismatch at an honest custodian or witnesses an explicit
     hash collision on the observed transcript.
4. **Descriptive Falsifiers**:
   - `unchecked_d_opening_leaks_secret_inner_product`: skipping `compare_views` between opening `d`
     and opening `check` leaks `-<δ, b>` when `d` is shifted by `δ`.
   - `reused_mask_u_reveals_secret_vector`: reusing mask `u` across distinct `χ_1 ≠ χ_2` determines
     `a` uniquely via `(χ_1 - χ_2) * a = d_1 - d_2`.
   - `compressing_hash_not_globally_injective` & `no_collision_on_trace_satisfiable_for_compressing_hash`:
     pigeonhole refutation of global injectivity for any compressing hash `H : Fin 3 → Fin 2`,
     contrasted with satisfiability of `¬ HasHashCollision H (viewCompareTrace recv own)`.
-/

namespace Dsig.DarkCoord.CollabProverPrivacy

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Ext5Field Dsig.Crypto.OuterWrap CommRingOps LawfulCommRing

def vscale {R : Type} [CommRingOps R] (c : R) (v : List R) : List R := v.map (mul c)
def vneg {R : Type} [CommRingOps R] (v : List R) : List R := v.map neg
def vsub {R : Type} [CommRingOps R] (u v : List R) : List R := vadd u (vneg v)

theorem vscale_length {R : Type} [CommRingOps R] (c : R) (v : List R) : (vscale c v).length = v.length :=
  List.length_map ..

section VectorOps

variable {R : Type} [LawfulCommRing R]
local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩
local instance : Std.Associative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_assoc⟩
local instance : Std.Commutative (CommRingOps.mul (R := R)) := ⟨LawfulCommRing.mul_comm⟩

theorem vadd_vsub_cancel : ∀ (x y : List R), x.length = y.length → vadd x (vsub y x) = y
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [vsub, vneg, List.map_cons, vadd, List.cons.injEq]
      refine ⟨?_, vadd_vsub_cancel as bs (Nat.succ.inj h)⟩
      rw [add_comm b (neg a), ← add_assoc, add_right_neg, zero_add]

theorem vsub_vadd_cancel : ∀ (x u : List R), x.length = u.length → vsub (vadd x u) x = u
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [vsub, vneg, List.map_cons, vadd, List.cons.injEq]
      refine ⟨?_, vsub_vadd_cancel as bs (Nat.succ.inj h)⟩
      rw [add_comm a b, add_assoc, add_right_neg, add_zero]

theorem rdot_vneg : ∀ (a b : List R), rdot (vneg a) b = neg (rdot a b)
  | [], _ => by show (zero : R) = neg zero; exact (neg_zero R).symm
  | _ :: _, [] => by show (zero : R) = neg zero; exact (neg_zero R).symm
  | a :: as, b :: bs => by
      show add (mul (neg a) b) (rdot (vneg as) bs) = neg (add (mul a b) (rdot as bs))
      rw [rdot_vneg as bs, neg_mul, neg_add]

/-! ## 1. Exact residual identity & 304-bit soundness of `verified_dot_ext5` -/

/-- **Exact check residual identity (`verified_dot_ext5`).**
Given honest private vectors `a, b`, fresh uniform blinding vector `u`, and adversary-injected
additive errors `e_z` (on `z = <a, b> + e_z`) and `e_w` (on `w = <u, b> + e_w`), the opened check
`χ * z + w - <χ * a + u, b>` equals `χ * e_z + e_w` identically — completely independent of the
honest private vectors `(a, b)`! -/
theorem replicated_dot_check_exact_residual
    (χ e_z e_w : R) (a b u : List R) :
    let z := add (rdot a b) e_z
    let w := add (rdot u b) e_w
    let d := vadd (vscale χ a) u
    sub (add (mul χ z) w) (rdot d b) = add (mul χ e_z) e_w := by
  dsimp only
  rw [rdot_vadd, vscale, rdot_scale, left_distrib, sub_eq_add_neg, neg_add]
  have h1 : add (add (add (mul χ (rdot a b)) (mul χ e_z)) (add (rdot u b) e_w))
      (add (neg (mul χ (rdot a b))) (neg (rdot u b)))
    = add (add (mul χ (rdot a b)) (neg (mul χ (rdot a b))))
        (add (add (rdot u b) (neg (rdot u b))) (add (mul χ e_z) e_w)) := by ac_rfl
  rw [h1, add_right_neg, add_right_neg, zero_add, zero_add]

/-- **Per-round view-hiding bijection (`u ↦ χ * a + u`)**.
For ANY secret vector `a`, ANY public challenge `χ`, and ANY observed masked opening `d` of equal
length, there exists a UNIQUE blinding vector `u` (`u = d - χ * a`) satisfying `χ * a + u = d`.
Hence for uniform one-time `u`, the distribution of `d` is uniform and independent of `a`. -/
theorem replicated_dot_check_view_hiding
    (χ : R) (a d : List R) (hlen : a.length = d.length) :
    let u := vsub d (vscale χ a)
    vadd (vscale χ a) u = d ∧
      ∀ u', u'.length = d.length → vadd (vscale χ a) u' = d → u' = u := by
  dsimp only
  have hlen' : (vscale χ a).length = d.length := by rw [vscale_length, hlen]
  refine ⟨vadd_vsub_cancel (vscale χ a) d hlen', fun u' hu' heq => ?_⟩
  have hsub := congrArg (fun v => vsub v (vscale χ a)) heq
  rw [vsub_vadd_cancel (vscale χ a) u' (by omega)] at hsub
  exact hsub

/-- **Zero-sum mask view hiding (`sum_exts` / `zero_sum_ext`)**.
Corrupt custodian 0 knows its own pairwise tapes `(R0, R1)` and sees honest custodians' masked
messages `m1 = v1 + R1 - R2` and `m2 = v2 + R2 - R0`. For ANY alternative honest share pair
`(v1', v2')` having the same public sum `v1' + v2' = v1 + v2`, there is a UNIQUE hidden tape
value `R2'` (`R2' = R2 + (v1' - v1)`) producing the exact same `(m1, m2)`. -/
theorem zero_sum_mask_view_hiding
    (R0 R1 R2 v1 v2 v1' v2' : R)
    (hsum : add v1' v2' = add v1 v2) :
    let m1 := sub (add v1 R1) R2
    let m2 := sub (add v2 R2) R0
    let R2' := add R2 (sub v1' v1)
    sub (add v1' R1) R2' = m1 ∧
      sub (add v2' R2') R0 = m2 ∧
      ∀ r, sub (add v1' R1) r = m1 → r = R2' := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
    have h1 : add (add v1' R1) (add (neg R2) (add (neg v1') v1))
        = add (add v1' (neg v1')) (add (add v1 R1) (neg R2)) := by ac_rfl
    rw [h1, add_right_neg, zero_add]
  · rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    have h1 : add (add v2' (add R2 (add v1' (neg v1)))) (neg R0)
        = add (add (add v1' v2') (neg v1)) (add R2 (neg R0)) := by ac_rfl
    rw [h1, hsum]
    have h2 : add (add (add v1 v2) (neg v1)) (add R2 (neg R0))
        = add (add v1 (neg v1)) (add (add v2 R2) (neg R0)) := by ac_rfl
    rw [h2, add_right_neg, zero_add]
  · intro r hr
    have h1 : sub (add v1' R1) r = sub (add v1' R1) (add R2 (sub v1' v1)) := by
      rw [hr, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
      have e : add (add v1' R1) (add (neg R2) (add (neg v1') v1))
          = add (add v1' (neg v1')) (add (add v1 R1) (neg R2)) := by ac_rfl
      rw [e, add_right_neg, zero_add]
    rw [sub_eq_add_neg, sub_eq_add_neg] at h1
    have h2 := add_left_cancel h1
    have h3 := congrArg neg h2
    rwa [neg_neg, neg_neg] at h3

end VectorOps

/-! ## 2. 304-bit `Ext5` dot-product soundness -/

/-- The `Ext5` challenge field exceeds `2^304` elements (`p61^5 > 2^304`). -/
theorem ext5_card_gt_2_304 : 2 ^ 304 < Dsig.Piop.p61 ^ 5 := by decide +kernel

/-- **Active soundness of `verified_dot_ext5` over `Ext5`.**
If an active custodian injects ANY nonzero additive error `e_z ≠ 0` into the dot product
`z = <a, b> + e_z`, then for ANY error `e_w` injected into `w = <u, b> + e_w` and ANY `Nodup`
challenge set `S ⊆ Ext5`, at most `1` challenge `χ ∈ S` passes `check = χ * e_z + e_w = 0`
(probability `<= 1 / |Ext5| < 2^-304`). -/
theorem replicated_dot_check_sound
    (e_z e_w : Ext5) (hne : e_z ≠ zero)
    (a b u : List Ext5) (S : List Ext5) (hS : S.Nodup) :
    (S.filter fun χ =>
      let z := add (rdot a b) e_z
      let w := add (rdot u b) e_w
      let d := vadd (vscale χ a) u
      decide (sub (add (mul χ z) w) (rdot d b) = zero)).length ≤ 1 := by
  let q : UniPoly Ext5 := ⟨[e_w, e_z]⟩
  have hfilt :
      (S.filter fun χ =>
        let z := add (rdot a b) e_z
        let w := add (rdot u b) e_w
        let d := vadd (vscale χ a) u
        decide (sub (add (mul χ z) w) (rdot d b) = zero))
      = S.filter fun χ => decide (q.eval χ = zero) := by
    apply List.filter_congr
    intro χ _
    apply decide_eq_decide.mpr
    rw [replicated_dot_check_exact_residual χ e_z e_w a b u]
    show add (mul χ e_z) e_w = zero ↔ add e_w (mul χ (add e_z (mul χ zero))) = zero
    rw [mul_zero, add_zero, add_comm]
  rw [hfilt]
  exact schwartzZippel_roots_le_deg 1 q S hS (by simp [q]) ⟨e_z, by simp [q], hne⟩

/-! ## 3. Replicated view-comparison catch against one deviating custodian -/

/-- Explicit hash-collision event on a finite observed preimage transcript `trace : List V`:
two distinct inputs queried during execution map to the same digest under `H`.
Unlike global injectivity `∀ x y, H x = H y → x = y` (which is provably `False` by pigeonhole for
any compressing hash `|D| < |V|`), `¬ HasHashCollision H trace` is satisfiable on concrete
compressing hashes whenever the finite observed transcript contains no collision pair. -/
def HasHashCollision {V D : Type} (H : V → D) (trace : List V) : Prop :=
  ∃ x ∈ trace, ∃ y ∈ trace, x ≠ y ∧ H x = H y

/-- The finite list of preimages hashed across the 3 custodians during `open_replicated_words`. -/
def viewCompareTrace {V : Type} (recv own : Fin 3 → V) : List V :=
  (List.finRange 3).map recv ++ (List.finRange 3).map own

/-- **View-comparison catches any single deviating custodian (`open_replicated_words`).**
In 3-party replicated secret sharing, custodian `i` receives component `(i + 2) mod 3` from
`(i + 1) mod 3` and compares its digest `H(recv[i])` against custodian `(i + 2) mod 3`'s digest
`H(own[(i + 2) mod 3])`. If at most one custodian `corrupt : Fin 3` deviates (so the two honest
custodians faithfully hash their true `own` share and compare received digests), and no hash
collision occurs on the observed transcript (`¬ HasHashCollision H (viewCompareTrace recv own)`),
then every honest custodian's received share equals `trueVal[(i + 2) % 3]`. -/
theorem view_comparison_catches_single_deviator
    {V D : Type} (H : V → D)
    (corrupt : Fin 3) (trueVal recv own : Fin 3 → V)
    (hNoColl : ¬ HasHashCollision H (viewCompareTrace recv own))
    (hHonestOwn : ∀ p : Fin 3, p ≠ corrupt → own p = trueVal p)
    (hAllMatch : ∀ p : Fin 3, p ≠ corrupt → H (recv p) = H (own ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩))
    (hHonestSend : ∀ p : Fin 3, ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ≠ corrupt →
      recv p = trueVal ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩) :
    ∀ p : Fin 3, p ≠ corrupt → recv p = trueVal ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  intro p hp
  let sender : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let owner : Fin 3 := ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  by_cases hs : sender = corrupt
  · -- Sender is corrupt, so owner ≠ corrupt (since `p`, `sender`, `owner` are pairwise distinct!).
    have ho : owner ≠ corrupt := by
      intro hEq
      have h1 : sender.val = owner.val := by rw [hs, hEq]
      simp only [sender, owner] at h1
      omega
    have hmatch := hAllMatch p hp
    have hown := hHonestOwn owner ho
    have hrec : recv p = own owner := by
      refine Classical.byContradiction fun hne => ?_
      apply hNoColl
      refine ⟨recv p, ?_, own owner, ?_, hne, hmatch⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨owner, List.mem_finRange owner, rfl⟩)
    rw [hrec, hown]
  · exact hHonestSend p hs

/-- **Constructive dichotomy form**: if view comparison passes at honest custodians while a corrupt
sender tampers `recv p ≠ trueVal owner`, we directly exhibit an explicit `HasHashCollision` on
`viewCompareTrace recv own`. -/
theorem view_comparison_tamper_yields_hash_collision
    {V D : Type} (H : V → D)
    (corrupt p : Fin 3) (trueVal recv own : Fin 3 → V)
    (hp : p ≠ corrupt)
    (hHonestOwn : ∀ q : Fin 3, q ≠ corrupt → own q = trueVal q)
    (hAllMatch : ∀ q : Fin 3, q ≠ corrupt → H (recv q) = H (own ⟨(q.val + 2) % 3, Nat.mod_lt _ (by omega)⟩))
    (hHonestSend : ∀ q : Fin 3, ⟨(q.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ≠ corrupt →
      recv q = trueVal ⟨(q.val + 2) % 3, Nat.mod_lt _ (by omega)⟩)
    (hTamper : recv p ≠ trueVal ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩) :
    HasHashCollision H (viewCompareTrace recv own) := by
  let sender : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let owner : Fin 3 := ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  by_cases hs : sender = corrupt
  · have ho : owner ≠ corrupt := by
      intro hEq
      have h1 : sender.val = owner.val := by rw [hs, hEq]
      simp only [sender, owner] at h1
      omega
    have hown : own owner = trueVal owner := hHonestOwn owner ho
    refine ⟨recv p, List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩),
      own owner, List.mem_append_right _ (List.mem_map.mpr ⟨owner, List.mem_finRange owner, rfl⟩),
      ?_, hAllMatch p hp⟩
    rw [hown]
    exact hTamper
  · exact False.elim (hTamper (hHonestSend p hs))

/-! ## 4. Descriptive falsifiers -/

/-- **Falsifier (`unchecked_d_opening_leaks_secret_inner_product`)**: if `compare_views` is NOT run
between opening `d` and opening `check`, a deviating custodian shifting `d` to `d + δ` causes the
opened `check` to equal `(χ * e_z + e_w) - <δ, b>`, directly leaking honest peers' private vector
`b` via `<δ, b>`! -/
theorem unchecked_d_opening_leaks_secret_inner_product
    (χ e_z e_w : Ext5) (a b u delta : List Ext5) :
    let z := add (rdot a b) e_z
    let w := add (rdot u b) e_w
    let dTampered := vadd (vadd (vscale χ a) u) delta
    sub (add (mul χ z) w) (rdot dTampered b) = sub (add (mul χ e_z) e_w) (rdot delta b) := by
  dsimp only
  have hres := replicated_dot_check_exact_residual χ e_z e_w a b u
  dsimp only at hres
  rw [rdot_vadd, sub_eq_add_neg, neg_add, ← add_assoc,
    ← sub_eq_add_neg (add (mul χ (add (rdot a b) e_z)) (add (rdot u b) e_w)) (rdot (vadd (vscale χ a) u) b),
    hres, ← sub_eq_add_neg]

/-- **Falsifier (`reused_mask_u_reveals_secret_vector`)**: reusing the same unknown blinding
vector `u` across two distinct challenges `χ_1 ≠ χ_2` determines BOTH the secret vector `a` and
the unknown mask `u` uniquely over `Ext5`: subtracting `h1 - h2` eliminates the distinct unknown
masks `(u, u')` to give `(χ_1 - χ_2) * (a - a') = 0`, forcing `a = a'` and hence `u = u'`. -/
theorem reused_mask_u_reveals_secret_vector
    (χ1 χ2 : Ext5) (a a' u u' : List Ext5) (hdiff : χ1 ≠ χ2)
    (hlen : a.length = a'.length) (hlu : u.length = a.length) (hlu' : u'.length = a.length)
    (h1 : vadd (vscale χ1 a) u = vadd (vscale χ1 a') u')
    (h2 : vadd (vscale χ2 a) u = vadd (vscale χ2 a') u') :
    a = a' ∧ u = u' := by
  have haux : ∀ (xs xs' ys ys' : List Ext5),
      xs.length = xs'.length → ys.length = xs.length → ys'.length = xs.length →
      vadd (vscale χ1 xs) ys = vadd (vscale χ1 xs') ys' →
      vadd (vscale χ2 xs) ys = vadd (vscale χ2 xs') ys' →
      xs = xs' ∧ ys = ys' := by
    intro xs
    induction xs with
    | nil =>
      intro xs' ys ys' hl hly hly' _ _
      cases xs' with
      | nil =>
        cases ys with
        | nil =>
          cases ys' with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hly'
        | cons _ _ => simp at hly
      | cons _ _ => simp at hl
    | cons x xs ih =>
      intro xs' ys ys' hl hly hly' he1 he2
      cases xs' with
      | nil => simp at hl
      | cons x' xs' =>
        cases ys with
        | nil => simp at hly
        | cons y ys =>
          cases ys' with
          | nil => simp at hly'
          | cons y' ys' =>
            simp only [vscale, vadd, List.map_cons, List.cons.injEq] at he1 he2
            have hhead1 : add (mul χ1 x) y = add (mul χ1 x') y' := he1.1
            have hhead2 : add (mul χ2 x) y = add (mul χ2 x') y' := he2.1
            -- Subtract `hhead1 - hhead2` to eliminate both unknown masks `y` and `y'`.
            have hcancel : sub (add (mul χ1 x) y) (add (mul χ2 x) y)
                = sub (add (mul χ1 x') y') (add (mul χ2 x') y') := by
              rw [hhead1, hhead2]
            have hsimpL : sub (add (mul χ1 x) y) (add (mul χ2 x) y) = mul (sub χ1 χ2) x := by
              field_alg
            have hsimpR : sub (add (mul χ1 x') y') (add (mul χ2 x') y') = mul (sub χ1 χ2) x' := by
              field_alg
            rw [hsimpL, hsimpR] at hcancel
            have hsub : mul (sub χ1 χ2) (sub x x') = zero := by
              rw [mul_sub, hcancel, sub_self]
            have hx : x = x' := by
              rcases LawfulIntegralDomain.mul_eq_zero _ _ hsub with hχ | ha
              · exact absurd (eq_of_sub_eq_zero hχ) hdiff
              · exact eq_of_sub_eq_zero ha
            subst hx
            have hy : y = y' := by
              rw [add_comm (mul χ1 x) y, add_comm (mul χ1 x) y'] at hhead1
              exact add_right_cancel hhead1
            subst hy
            have ⟨htx, hty⟩ := ih xs' ys ys' (by simp at hl; omega) (by simp at hly; omega)
              (by simp at hly'; omega) he1.2 he2.2
            exact ⟨congrArg (x :: ·) htx, congrArg (y :: ·) hty⟩
  exact haux a a' u u' hlen hlu hlu' h1 h2

/-- **Falsifier (`compressing_hash_not_globally_injective`)**: ANY compressing function
`H : Fin 3 → Fin 2` fails global injectivity `∀ x y, H x = H y → x = y` by pigeonhole —
explaining why global injectivity makes a theorem over compressing hashes vacuously true. -/
theorem compressing_hash_not_globally_injective (H : Fin 3 → Fin 2) :
    ¬ (∀ x y : Fin 3, H x = H y → x = y) := by
  intro hInj
  have h01 : H 0 ≠ H 1 := fun h => by have := hInj 0 1 h; exact absurd this (by decide)
  have h02 : H 0 ≠ H 2 := fun h => by have := hInj 0 2 h; exact absurd this (by decide)
  have h12 : H 1 ≠ H 2 := fun h => by have := hInj 1 2 h; exact absurd this (by decide)
  have h0 := (H 0).isLt
  have h1 := (H 1).isLt
  have h2 := (H 2).isLt
  have : (H 0).val ≠ (H 1).val := fun h => h01 (Fin.ext h)
  have : (H 0).val ≠ (H 2).val := fun h => h02 (Fin.ext h)
  have : (H 1).val ≠ (H 2).val := fun h => h12 (Fin.ext h)
  omega

/-- **Non-vacuity witness (`no_collision_on_trace_satisfiable_for_compressing_hash`)**: unlike
global injectivity, `¬ HasHashCollision H (viewCompareTrace recv own)` IS satisfiable on a
concrete compressing hash `H : Nat → Fin 2` whenever no two distinct observed shares collide. -/
theorem no_collision_on_trace_satisfiable_for_compressing_hash :
    let H : Nat → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩
    let own : Fin 3 → Nat := fun p => p.val % 2
    let recv : Fin 3 → Nat := fun p => (p.val + 2) % 3 % 2
    ¬ HasHashCollision H (viewCompareTrace recv own) := by
  intro H own recv ⟨x, hx, y, hy, hne, hEq⟩
  have hlt : ∀ z ∈ viewCompareTrace recv own, z < 2 := by
    intro z hz
    simp only [viewCompareTrace, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩ <;> exact Nat.mod_lt _ (by decide)
  have hx2 := hlt x hx
  have hy2 := hlt y hy
  have hval : x % 2 = y % 2 := congrArg Fin.val hEq
  omega

/-! ## 5. Compile-Time IACR Axiom & Vacuity Audit -/

/--
info: [IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.replicated_dot_check_exact_residual | axioms: [propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.replicated_dot_check_view_hiding | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.zero_sum_mask_view_hiding | axioms: [propext] | vacuity: clean | prop_hyps: 1 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.replicated_dot_check_sound | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 2 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.view_comparison_catches_single_deviator | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [Dsig.DarkCoord.CollabProverPrivacy.HasHashCollision, Dsig.DarkCoord.CollabProverPrivacy.viewCompareTrace, param:H, param:own, param:recv, param:trueVal]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.view_comparison_tamper_yields_hash_collision | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 5 | pred_hyps: [param:H, param:own, param:recv, param:trueVal]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.reused_mask_u_reveals_secret_vector | axioms: [Classical.choice, Quot.sound, propext] | vacuity: clean | prop_hyps: 6 | pred_hyps: [Dsig.Crypto.OuterWrap.vadd, Dsig.DarkCoord.CollabProverPrivacy.vscale]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.compressing_hash_not_globally_injective | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
[IACR-AUDIT PASS] Dsig.DarkCoord.CollabProverPrivacy.no_collision_on_trace_satisfiable_for_compressing_hash | axioms: [Quot.sound, propext] | vacuity: clean | prop_hyps: 0 | pred_hyps: [none]
-/
#guard_msgs in
#audit_iacr_theorems [
  replicated_dot_check_exact_residual,
  replicated_dot_check_view_hiding,
  zero_sum_mask_view_hiding,
  replicated_dot_check_sound,
  view_comparison_catches_single_deviator,
  view_comparison_tamper_yields_hash_collision,
  reused_mask_u_reveals_secret_vector,
  compressing_hash_not_globally_injective,
  no_collision_on_trace_satisfiable_for_compressing_hash
]

end Dsig.DarkCoord.CollabProverPrivacy
