import DragonsBreath.PositiveCryptanalysis

/-!
# Cauchy-Mask `spray.rs` `T`-Privacy, Ramp/Pre-Commit Forgery Floors, & `k`-Probe Post-Commit `SRPM3` Soundness

Consolidates the unique algebraic & cryptanalytic droplet theorems onto `DragonsBreath.Fld`,
`DragonsBreath.DropletSwarm`, and `DragonsBreath.PositiveCryptanalysis` (zero duplicate `M31`
primality or Lagrange engines):

1. **`broadcast_all_droplets_breaks_ramp_privacy` (Negative Floor):**
   Sending `M ≥ K + T` evaluations of a degree-`(K + T - 1)` multi-secret ramp polynomial
   `List.ofFn x ++ List.ofFn r` at distinct points `pts` uniquely determines **all `K` secret
   inputs `x`** and **all `T` random masks `r`**.
2. **`precommit_gamma_forgery_floor` (Negative Floor):**
   If challenge `γ` is known before workers commit their responses:
   - A single worker (`w ≥ 2`) constructs nonzero `δ = constructPrecommitDelta hw γ` satisfying
     `dotVec γ δ = 0` and `dotVec γ (y + δ) = dotVec γ y`;
   - Colluding workers (`SRPM3` Obs. 1) construct the monic polynomial `numer (γ₀ :: honestPts)`
     of top coefficient `1` vanishing at `γ₀` and at every honest point `β ∈ honestPts`.
3. **`cauchy_ramp_disjoint_t_privacy` (Exact `dragons-breath-core/src/spray.rs` Cauchy Encoder):**
   For `cauchySprayedDroplet α dataRow β x R = dotVec dataRow x + dotVec (cauchyMaskRow α β) R`
   with `cauchyMaskRow α β t = (β - α t)⁻¹`, any coalition observing `m ≤ T` droplets at distinct
   evaluation points `β` disjoint from distinct mask poles `α` sees an explicit two-sided uniform
   bijection on `Fin T → F` between any two secrets `x₁, x₂ : Fin K → F`.
4. **`postcommit_freivalds_k_probe_exact_cheat_rate` & `m31_postcommit_freivalds_k_probe`:**
   Extends `postcommit_freivalds_exact_cheat_rate` across `k` independent post-commit probes
   `Γ : Fin k → Fin w → F`, proving `acceptScheduleCount * (card F)^k = card (Fin k → Fin w → F)`
   for every committed `adv X W ≠ honestMatVec X W` (instantiated over `Fin m31`).
-/

namespace DragonsBreath.CauchyRampAndFloors

open Lean.Grind DragonsBreath FinEnum DragonsBreath.DropletSwarm DragonsBreath.PositiveCryptanalysis

universe u

/-! ## 1. Multi-Secret Ramp Broadcast Leak Floor (`broadcast_all_droplets_breaks_ramp_privacy`) -/

section RampFloors

variable {F : Type u} [Fld F]

/-- Degree-`(K + T - 1)` multi-secret ramp polynomial `P_{x, r}(Z) = ∑_{j < K} x_j Z^j + Z^K ∑_{t < T} r_t Z^t`. -/
def multiRampPoly {K T : Nat} (x : Fin K → F) (r : Fin T → F) : List F :=
  List.ofFn x ++ List.ofFn r

theorem multiRampPoly_length {K T : Nat} (x : Fin K → F) (r : Fin T → F) :
    (multiRampPoly x r).length = K + T := by
  simp [multiRampPoly]

private theorem append_inj_of_eq_len {α : Type u} :
    ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = a₂.length → a₁ ++ b₁ = a₂ ++ b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], b₁, [], b₂, _, h => ⟨rfl, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | x :: xs, b₁, y :: ys, b₂, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, List.cons.injEq] at h
    rcases append_inj_of_eq_len xs b₁ ys b₂ hlen h.2 with ⟨hxs, hb⟩
    exact ⟨by rw [h.1, hxs], hb⟩

private theorem ofFn_injective {α : Type u} {n : Nat} {u v : Fin n → α}
    (h : List.ofFn u = List.ofFn v) : u = v := by
  funext i
  have hi := congrArg (fun l => l[i.val]?) h
  simpa [List.getElem?_ofFn] using hi

/-- **Negative Floor (`broadcast_all_droplets_breaks_ramp_privacy`):**
    Observing `pts.length ≥ K + T` evaluations of `multiRampPoly x r` at distinct points `pts`
    uniquely determines all `K` secrets `x` and all `T` masks `r`. -/
theorem broadcast_all_droplets_breaks_ramp_privacy
    {K T : Nat} (pts : List F)
    (hnd : pts.Nodup) (hlen : K + T ≤ pts.length)
    (x₁ x₂ : Fin K → F) (r₁ r₂ : Fin T → F)
    (heval : ∀ β ∈ pts, eval (multiRampPoly x₁ r₁) β = eval (multiRampPoly x₂ r₂) β) :
    x₁ = x₂ ∧ r₁ = r₂ := by
  have hp : multiRampPoly x₁ r₁ = multiRampPoly x₂ r₂ :=
    eq_of_agree pts hnd _ _
      (by rw [multiRampPoly_length, multiRampPoly_length])
      (by rw [multiRampPoly_length]; exact hlen)
      heval
  have hsplit := append_inj_of_eq_len (List.ofFn x₁) (List.ofFn r₁) (List.ofFn x₂) (List.ofFn r₂)
    (by simp) hp
  exact ⟨ofFn_injective hsplit.1, ofFn_injective hsplit.2⟩

/-! ## 2. Pre-Commit `γ` Single-Worker & Colluding Forgery Floor (`precommit_gamma_forgery_floor`) -/

/-- Pad `(d0, d1)` with zeros across coordinates `2 .. w - 1`. -/
def pad2 {w : Nat} (d0 d1 : F) : Fin w → F :=
  fun j => if j.val = 0 then d0 else if j.val = 1 then d1 else 0

private theorem fsum_split_two {w : Nat} (hw : 2 ≤ w) (f : Fin w → F)
    (hzero : ∀ j : Fin w, 2 ≤ j.val → f j = 0) :
    fsum w f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rcases w with _ | _ | m
  · omega
  · omega
  · rw [fsum_succ, fsum_succ]
    have htail : fsum m (fun i => f i.succ.succ) = 0 := by
      rw [← fsum_const_zero m]
      exact fsum_congr (fun i => hzero i.succ.succ (by simp [Fin.val_succ]))
    rw [htail]
    have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
    have h1 : (0 : Fin (m + 1)).succ = (⟨1, by omega⟩ : Fin (m + 2)) := rfl
    rw [h0, h1]
    grind

theorem dotVec_pad2 {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) (d0 d1 : F) :
    dotVec γ (pad2 d0 d1) = γ ⟨0, by omega⟩ * d0 + γ ⟨1, by omega⟩ * d1 := by
  unfold dotVec
  rw [fsum_split_two hw _ (fun j hj => by
    unfold pad2
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    simp [h0, h1]; grind)]
  simp [pad2]

/-- Explicit nonzero pre-commit single-worker perturbation `δ` orthogonal to `γ` (`w ≥ 2`). -/
def constructPrecommitDelta [DecidableEq F] {w : Nat} (hw : 2 ≤ w) (γ : Fin w → F) : Fin w → F :=
  let g0 := γ ⟨0, by omega⟩
  let g1 := γ ⟨1, by omega⟩
  if g0 ≠ 0 ∨ g1 ≠ 0 then pad2 (-g1) g0 else pad2 1 0

theorem numer_length_exact : ∀ pts : List F, (numer pts).length = pts.length + 1
  | [] => rfl
  | s :: ss => by
    have ih := numer_length_exact ss
    simp only [numer, length_padd, length_scale, List.length_cons, ih]
    omega

theorem numer_top_one : ∀ pts : List F, coef (numer pts) pts.length = 1
  | [] => rfl
  | s :: ss => by
    have ih := numer_top_one ss
    have hlen := numer_length_exact ss
    simp only [numer, List.length_cons, coef_padd, coef_scale]
    have hhigh : coef (numer ss) (ss.length + 1) = 0 := by
      unfold coef List.getD
      rw [List.getElem?_eq_none (by omega)]
      rfl
    have hshift : coef ((0 : F) :: numer ss) (ss.length + 1) = coef (numer ss) ss.length := rfl
    rw [hhigh, hshift, ih]
    grind

/-- **Negative Floor (`precommit_gamma_forgery_floor`):**
    Knowing `γ` before committing responses enables 100% undetected single-worker nonzero perturbation
    `δ` (`dotVec γ (y + δ) = dotVec γ y`) AND colluding monic vanishing polynomial `numer (γ₀ :: honestPts)`. -/
theorem precommit_gamma_forgery_floor
    [DecidableEq F] {w : Nat} (hw : 2 ≤ w)
    (γ y : Fin w → F) (γ₀ : F) (honestPts : List F) :
    let δ := constructPrecommitDelta hw γ
    let ePoly := numer (γ₀ :: honestPts)
    (∃ j : Fin w, δ j ≠ 0) ∧
    dotVec γ δ = 0 ∧
    dotVec γ (fun j => y j + δ j) = dotVec γ y ∧
    coef ePoly (honestPts.length + 1) = 1 ∧
    eval ePoly γ₀ = 0 ∧
    (∀ β ∈ honestPts, eval ePoly β = 0) := by
  intro δ ePoly
  have hδ : (∃ j : Fin w, δ j ≠ 0) ∧ dotVec γ δ = 0 := by
    dsimp only [δ, constructPrecommitDelta]
    by_cases hg : γ ⟨0, by omega⟩ ≠ 0 ∨ γ ⟨1, by omega⟩ ≠ 0
    · simp only [hg, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rcases hg with hg0 | hg1
        · exact ⟨⟨1, by omega⟩, by simp [pad2]; exact hg0⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [pad2, ↓reduceIte]
          intro hneg
          exact hg1 (by grind)
      · rw [dotVec_pad2 hw]; grind
    · simp only [hg, ↓reduceIte]
      have hg0 : γ ⟨0, by omega⟩ = 0 := Classical.byContradiction (fun h => hg (Or.inl h))
      refine ⟨⟨⟨0, by omega⟩, by simp [pad2]; exact Fld.one_ne_zero⟩, ?_⟩
      rw [dotVec_pad2 hw, hg0]; grind
  have hdot_add : dotVec γ (fun j => y j + δ j) = dotVec γ y := by
    unfold dotVec
    have hlin : fsum w (fun j => γ j * (y j + δ j)) =
        fsum w (fun j => γ j * y j) + fsum w (fun j => γ j * δ j) := by
      rw [← fsum_add]; exact fsum_congr (fun j => by grind)
    rw [hlin]
    change dotVec γ y + dotVec γ δ = dotVec γ y
    rw [hδ.2]; grind
  refine ⟨hδ.1, hδ.2, hdot_add, numer_top_one (γ₀ :: honestPts), ?_, ?_⟩
  · dsimp only [ePoly]
    rw [eval_numer]
    exact lprod_eq_zero_of_mem _ (List.mem_map.mpr ⟨γ₀, List.mem_cons_self, by grind⟩)
  · intro β hβ
    dsimp only [ePoly]
    rw [eval_numer]
    exact lprod_eq_zero_of_mem _ (List.mem_map.mpr ⟨β, List.mem_cons_of_mem γ₀ hβ, by grind⟩)

end RampFloors

/-! ## 3. Exact `spray.rs` Cauchy-Mask `T`-Privacy (`cauchy_ramp_disjoint_t_privacy`) -/

section CauchySpray

variable {F : Type u} [Fld F] [DecidableEq F]

/-- Cauchy mask row `((β - α_0)⁻¹, ..., (β - α_{T-1})⁻¹)` (`dragons-breath-core/src/spray.rs:351–352`). -/
def cauchyMaskRow {T : Nat} (α : Fin T → F) (β : F) : Fin T → F :=
  fun t => Fld.inv (β - α t)

/-- Exact `spray.rs` systematic/LT + Cauchy-mask droplet value `⟨dataRow, x⟩ + ∑_{t < T} (β - α_t)⁻¹ R_t`. -/
def cauchySprayedDroplet {K T : Nat} (α : Fin T → F) (dataRow : Fin K → F) (β : F)
    (x : Fin K → F) (R : Fin T → F) : F :=
  dotVec dataRow x + dotVec (cauchyMaskRow α β) R

/-- Full monic evaluation `∏_{j < m} (z - α_lo j)`. -/
def fullPoleProd {m : Nat} (α_lo : Fin m → F) (z : F) : F :=
  eval (numer ((List.finRange m).map α_lo)) z

private theorem perm_finRange_cons_filter {m : Nat} (j : Fin m) :
    (List.finRange m).Perm (j :: (List.finRange m).filter (fun l => l != j)) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange m)]
  · intro x
    simp only [List.mem_finRange, List.mem_cons, List.mem_filter, true_and, bne_iff_ne]
    constructor
    · intro _; by_cases h : x = j <;> simp [h]
    · intro _; trivial
  · refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange m).filter _⟩
    simp

private theorem lprod_perm {l₁ l₂ : List F} (h : l₁.Perm l₂) : lprod l₁ = lprod l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [lprod, ih]
  | swap x y l => simp [lprod]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem fullPoleProd_eq_mul_numer_others {m : Nat} (α_lo : Fin m → F) (j : Fin m) (z : F) :
    fullPoleProd α_lo z = (z - α_lo j) * eval (numer (others α_lo j)) z := by
  unfold fullPoleProd others
  rw [eval_numer, eval_numer]
  have hp := (perm_finRange_cons_filter j).map (fun l => z - α_lo l)
  have heq := lprod_perm hp
  simp only [List.map_cons, lprod] at heq
  rw [List.map_map, List.map_map]
  exact heq

private theorem fullPoleProd_ne_zero {m : Nat} (α_lo : Fin m → F) (z : F)
    (hDisj : ∀ j : Fin m, z ≠ α_lo j) : fullPoleProd α_lo z ≠ 0 := by
  unfold fullPoleProd
  rw [eval_numer]
  apply lprod_ne_zero
  intro y hy
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact Fld.sub_ne_zero (hDisj j)

private theorem interpolate_reconstructs_eval {m : Nat} (α_lo : Fin m → F)
    (hα_inj : Function.Injective α_lo) (P : List F) (hPlen : P.length ≤ m) (z : F) :
    eval (interpolate α_lo (fun j => eval P (α_lo j))) z = eval P z := by
  let Q := interpolate α_lo (fun j => eval P (α_lo j))
  have hQlen : Q.length ≤ m := length_interpolate_le α_lo _
  have hListEq :
      List.ofFn (fun i : Fin m => coef Q i.val) = List.ofFn (fun i : Fin m => coef P i.val) := by
    apply eq_of_agree ((List.finRange m).map α_lo)
      (nodup_map_inj α_lo hα_inj (List.nodup_finRange m)) _ _ (by simp) (by simp)
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    rw [eval_ofFn_coef _ m Q hQlen, eval_ofFn_coef _ m P hPlen]
    exact eval_interpolate hα_inj (fun l => eval P (α_lo l)) j
  rw [← eval_ofFn_coef z m Q hQlen, ← eval_ofFn_coef z m P hPlen, hListEq]

/-- Explicit Cauchy mask shift `ΔR ∈ F^T` via rational partial-fraction Lagrange interpolation. -/
def cauchyMaskShift {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) : Fin T → F :=
  let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
  let δ : Fin m → F := fun i => dotVec (dataRows i) x₁ - dotVec (dataRows i) x₂
  let P := interpolate β (fun i => δ i * fullPoleProd α_lo (β i))
  fun t =>
    if ht : t.val < m then
      let j : Fin m := ⟨t.val, ht⟩
      eval P (α_lo j) * Fld.inv (lagDen α_lo j)
    else 0

def cauchyBijectionFwd {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => R t + ΔR t

def cauchyBijectionInv {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (dataRows : Fin m → Fin K → F) (β : Fin m → F)
    (x₁ x₂ : Fin K → F) (R' : Fin T → F) : Fin T → F :=
  let ΔR := cauchyMaskShift hm α dataRows β x₁ x₂
  fun t => R' t - ΔR t

private theorem fsum_prefix_zero_above {m : Nat} :
    ∀ {T : Nat} (hm : m ≤ T) (f : Fin T → F),
      (∀ t : Fin T, ¬ (t.val < m) → f t = 0) →
      fsum T f = fsum m (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
  | 0, hm, f, _ => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | T + 1, hm, f, hzero => by
    cases m with
    | zero =>
      rw [fsum_zero, ← fsum_const_zero (T + 1)]
      exact fsum_congr (fun t => hzero t (by omega))
    | succ m' =>
      rw [fsum_succ, fsum_succ]
      have hm' : m' ≤ T := by omega
      have ih := @fsum_prefix_zero_above m' T hm' (fun t => f t.succ) (fun t ht =>
        hzero t.succ (by simp [Fin.val_succ]; omega))
      rw [ih]
      rfl

/-- **Positive Theorem (`cauchy_ramp_disjoint_t_privacy` — Exact `spray.rs` Cauchy Encoder):**
    Any coalition observing `m ≤ T` droplets at distinct evaluation points `β : Fin m → F` disjoint
    from distinct Cauchy poles `α : Fin T → F` sees an exact two-sided uniform mask bijection on `F^T`
    between every pair of secret vectors `x₁, x₂ : Fin K → F`. -/
theorem cauchy_ramp_disjoint_t_privacy
    {K T m : Nat} (hm : m ≤ T)
    (α : Fin T → F) (hα_inj : Function.Injective α)
    (dataRows : Fin m → Fin K → F)
    (β : Fin m → F) (hβ_inj : Function.Injective β)
    (hDisjoint : ∀ (i : Fin m) (t : Fin T), β i ≠ α t)
    (x₁ x₂ : Fin K → F) :
    Function.LeftInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    Function.RightInverse
      (cauchyBijectionInv hm α dataRows β x₁ x₂)
      (cauchyBijectionFwd hm α dataRows β x₁ x₂) ∧
    (∀ (R : Fin T → F) (i : Fin m),
      cauchySprayedDroplet α (dataRows i) (β i) x₂ (cauchyBijectionFwd hm α dataRows β x₁ x₂ R) =
      cauchySprayedDroplet α (dataRows i) (β i) x₁ R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R; funext t; unfold cauchyBijectionFwd cauchyBijectionInv; grind
  · intro R'; funext t; unfold cauchyBijectionFwd cauchyBijectionInv; grind
  · intro R i
    unfold cauchySprayedDroplet cauchyBijectionFwd
    have hdot_lin :
        dotVec (cauchyMaskRow α (β i)) (fun t => R t + cauchyMaskShift hm α dataRows β x₁ x₂ t) =
        dotVec (cauchyMaskRow α (β i)) R + dotVec (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) := by
      unfold dotVec
      rw [← fsum_add]
      exact fsum_congr (fun t => by grind)
    rw [hdot_lin]
    let α_lo : Fin m → F := fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
    have hα_lo_inj : Function.Injective α_lo := fun j₁ j₂ heq =>
      Fin.ext (congrArg (@Fin.val T) (hα_inj heq))
    let δ : Fin m → F := fun l => dotVec (dataRows l) x₁ - dotVec (dataRows l) x₂
    let P := interpolate β (fun l => δ l * fullPoleProd α_lo (β l))
    have hPlen : P.length ≤ m := length_interpolate_le β _
    have hA_ne : fullPoleProd α_lo (β i) ≠ 0 :=
      fullPoleProd_ne_zero α_lo (β i) (fun j => hDisjoint i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
    have hDotShift : dotVec (cauchyMaskRow α (β i)) (cauchyMaskShift hm α dataRows β x₁ x₂) = δ i := by
      unfold dotVec
      rw [fsum_prefix_zero_above hm _ (fun t ht => by
        unfold cauchyMaskShift
        simp [ht]; grind)]
      have hTerm : ∀ j : Fin m,
          cauchyMaskRow α (β i) ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ *
            cauchyMaskShift hm α dataRows β x₁ x₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
          (eval P (α_lo j) * eval (lagBasis α_lo j) (β i)) * Fld.inv (fullPoleProd α_lo (β i)) := by
        intro j
        unfold cauchyMaskShift cauchyMaskRow
        simp only [j.isLt, ↓reduceDIte]
        let sub_ij := β i - α_lo j
        let B_ij := eval (numer (others α_lo j)) (β i)
        let A_i := fullPoleProd α_lo (β i)
        have hsub_ne : sub_ij ≠ 0 := Fld.sub_ne_zero (hDisjoint i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
        have hAB : A_i = sub_ij * B_ij := fullPoleProd_eq_mul_numer_others α_lo j (β i)
        have hInvRel : Fld.inv sub_ij = B_ij * Fld.inv A_i := by
          have h1 : Fld.inv sub_ij * A_i = B_ij := by
            rw [hAB]
            have hinv := Fld.mul_inv_cancel sub_ij hsub_ne
            grind
          have hA_inv := Fld.mul_inv_cancel A_i hA_ne
          calc
            Fld.inv sub_ij = Fld.inv sub_ij * (A_i * Fld.inv A_i) := by rw [hA_inv]; grind
            _ = (Fld.inv sub_ij * A_i) * Fld.inv A_i := by grind
            _ = B_ij * Fld.inv A_i := by rw [h1]
        change Fld.inv sub_ij * (eval P (α_lo j) * Fld.inv (lagDen α_lo j)) = _
        rw [hInvRel, lagBasis, eval_scale]
        change (B_ij * Fld.inv A_i) * (eval P (α_lo j) * Fld.inv (lagDen α_lo j)) =
          (eval P (α_lo j) * (Fld.inv (lagDen α_lo j) * B_ij)) * Fld.inv A_i
        grind
      rw [fsum_congr hTerm, ← fsum_mul]
      have hInterpSum : fsum m (fun j => eval P (α_lo j) * eval (lagBasis α_lo j) (β i)) =
          eval (interpolate α_lo (fun j => eval P (α_lo j))) (β i) := by
        unfold interpolate
        rw [eval_pfsum]
        exact fsum_congr (fun j => (eval_scale _ _ _).symm)
      rw [hInterpSum, interpolate_reconstructs_eval α_lo hα_lo_inj P hPlen (β i)]
      have hPeval : eval P (β i) = δ i * fullPoleProd α_lo (β i) :=
        eval_interpolate hβ_inj (fun l => δ l * fullPoleProd α_lo (β l)) i
      rw [hPeval]
      have hA_inv := Fld.mul_inv_cancel (fullPoleProd α_lo (β i)) hA_ne
      grind
    rw [hDotShift]
    dsimp only [δ]
    grind

end CauchySpray

/-! ## 4. Multi-Probe `k`-Schedule Post-Commit `SRPM3` Freivalds Soundness -/

section MultiProbeFreivalds

/-- Constructive `DecidableEq` on finite function spaces `Fin k → α`. -/
instance instDecidableEqFinFun {α : Type u} [DecidableEq α] : {k : Nat} → DecidableEq (Fin k → α)
  | 0, _f, _g => isTrue (funext (fun i => i.elim0))
  | k + 1, f, g =>
    if h0 : f 0 = g 0 then
      match instDecidableEqFinFun (fun i : Fin k => f i.succ) (fun i : Fin k => g i.succ) with
      | isTrue hrest => isTrue (funext (fun i => Fin.cases h0 (congrFun hrest) i))
      | isFalse hrest => isFalse (fun heq => hrest (funext (fun i => congrFun heq i.succ)))
    else
      isFalse (fun heq => h0 (congrFun heq 0))

/-- `k`-probe post-commit residual vector `(⟨adv X W, Γ r⟩ - ⟨X, W (Γ r)⟩)_{r < k} ∈ F^k`. -/
def freivaldsResidualSchedule {F : Type u} [Fld F] {K w k : Nat}
    (adv : (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F))
    (X : Fin K → F) (W : Fin K → Fin w → F)
    (Γ : Fin k → Fin w → F) : Fin k → F :=
  fun r => dotVec (adv X W) (Γ r) - dotVec X (sparkProbe W (Γ r))

/-- **Exact `k`-Probe Post-Commit Freivalds Soundness (`postcommit_freivalds_k_probe_exact_cheat_rate`):**
    1. Honest responses `honestMatVec X W` pass every `k`-probe schedule `Γ` (`0` false positives).
    2. For any committed `adv X W ≠ honestMatVec X W`, the accepting `k`-probe schedule count
       `fibreCount (freivaldsResidualSchedule adv X W) 0` satisfies
       `acceptScheduleCount * card (Fin k → F) = card (Fin k → Fin w → F)` (cheat rate `= 1 / |F|^k`). -/
theorem postcommit_freivalds_k_probe_exact_cheat_rate
    {F : Type u} [Fld F] [DecidableEq F] [FinEnum F] {K w : Nat}
    (adv : (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F))
    (X : Fin K → F) (W : Fin K → Fin w → F) (k : Nat) :
    (∀ Γ : Fin k → Fin w → F, freivaldsResidualSchedule honestMatVec X W Γ = 0) ∧
    (adv X W ≠ honestMatVec X W →
      fibreCount (freivaldsResidualSchedule (k := k) adv X W) 0 * card (Fin k → F) =
        card (Fin k → Fin w → F)) := by
  refine ⟨fun Γ => funext (fun r => by
    unfold freivaldsResidualSchedule
    rw [dotVec_honestMatVec, pi_zero_apply]; grind), fun hNe => ?_⟩
  let y := adv X W
  let hY := honestMatVec X W
  let φ : (Fin w → F) → F := fun γ => dotVec y γ - dotVec X (sparkProbe W γ)
  have hφ_eq : ∀ γ : Fin w → F, φ γ = fsum w (fun j => (y j - hY j) * γ j) := by
    intro γ
    dsimp only [φ, hY]
    rw [← dotVec_honestMatVec X W γ]
    unfold dotVec
    rw [← fsum_sub]
    exact fsum_congr (fun j => by grind)
  have hAdd1 : ∀ γ₁ γ₂ : Fin w → F, φ (γ₁ + γ₂) = φ γ₁ + φ γ₂ := by
    intro γ₁ γ₂
    rw [hφ_eq, hφ_eq, hφ_eq, ← fsum_add]
    exact fsum_congr (fun j => by simp only [pi_add_apply]; grind)
  have hex : ∃ j₀ : Fin w, y j₀ - hY j₀ ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hNe
    funext j
    apply Fld.eq_of_sub_eq_zero
    exact Classical.byContradiction (fun hj => hno ⟨j, hj⟩)
  obtain ⟨j₀, hj₀⟩ := hex
  have hSurj1 : ∀ b : F, ∃ γ : Fin w → F, φ γ = b := by
    intro b
    refine ⟨fun j => if j = j₀ then Fld.inv (y j₀ - hY j₀) * b else 0, ?_⟩
    rw [hφ_eq, fsum_single _ j₀ (fun j hj => by simp [hj]; grind)]
    simp only [↓reduceIte]
    have hinv := Fld.mul_inv_cancel (y j₀ - hY j₀) hj₀
    grind
  let Φ : (Fin k → Fin w → F) → (Fin k → F) := freivaldsResidualSchedule adv X W
  have hAddK : ∀ Γ₁ Γ₂ : Fin k → Fin w → F, Φ (Γ₁ + Γ₂) = Φ Γ₁ + Φ Γ₂ := by
    intro Γ₁ Γ₂
    funext r
    exact hAdd1 (Γ₁ r) (Γ₂ r)
  have hSurjK : ∀ bVec : Fin k → F, ∃ Γ : Fin k → Fin w → F, Φ Γ = bVec := by
    intro bVec
    refine ⟨fun r j => if j = j₀ then Fld.inv (y j₀ - hY j₀) * bVec r else 0, funext (fun r => ?_)⟩
    change φ (fun j => if j = j₀ then Fld.inv (y j₀ - hY j₀) * bVec r else 0) = bVec r
    rw [hφ_eq, fsum_single _ j₀ (fun j hj => by simp [hj]; grind)]
    simp only [↓reduceIte]
    have hinv := Fld.mul_inv_cancel (y j₀ - hY j₀) hj₀
    grind
  exact (card_eq_fibre_mul Φ hAddK hSurjK).symm

/-- Deployed `𝔽_{M31}` (`m31 = 2^31 - 1`) specialization of `postcommit_freivalds_k_probe_exact_cheat_rate`. -/
theorem m31_postcommit_freivalds_k_probe
    {K w : Nat}
    (adv : (Fin K → Fin m31) → (Fin K → Fin w → Fin m31) → (Fin w → Fin m31))
    (X : Fin K → Fin m31) (W : Fin K → Fin w → Fin m31) (k : Nat) :
    (∀ Γ : Fin k → Fin w → Fin m31, freivaldsResidualSchedule honestMatVec X W Γ = 0) ∧
    (adv X W ≠ honestMatVec X W →
      fibreCount (freivaldsResidualSchedule (k := k) adv X W) 0 * card (Fin k → Fin m31) =
        card (Fin k → Fin w → Fin m31)) :=
  postcommit_freivalds_k_probe_exact_cheat_rate adv X W k

end MultiProbeFreivalds

end DragonsBreath.CauchyRampAndFloors
