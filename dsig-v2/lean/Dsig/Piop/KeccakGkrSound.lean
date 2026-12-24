-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.KeccakGkrRound

/-!
# `Dsig.Piop.KeccakGkrSound` — the batched Keccak GKR of `dsig-keccak-gkr`, end to end

`verifyGkr` is `verify_with_r0` / `verify_in` of `crates/dsig-keccak-gkr/src/verifier.rs` in the
packed mode of a variant without checkpoint (`Keccak24`: 24 layers, `RC[23]` first;
`TurboShake12`: 12 layers, `RC[23] … RC[12]`), for a batch of `2^(p + Y)` instances in packs of
`2^p` (`p = min(4, log₂ B)`, `Shape::new`), with challenges in transcript order:

1. **the output point** `r₀ = (r_row (11), r_pack (p), r_y (Y))` and the prover's `top` value; the
   first claim is `(eq(r_pack, ·), r_y, eq(r_row, ·) on 1600 rows, top)` (`Row::Top`);
2. **the layers** (`Dsig.Piop.KeccakGkrRound.layerV`), `Y + 13` challenges each, round
   constants in GKR order;
3. **the input reduction** (`verify_inputs_with`): `11 + p` rounds of `(c₀, c₂)` with
   `c₁ = v + c₂` and `v ← c₀ + x (c₁ + x c₂)`, the prover's `below` value, and the check
   `v = w̃(ρ_row) · μ̃(ρ_pack) · below`; the input claim is at `ρ ++ r'_y`.

The Rust is another program. `KeccakGkrVerify.verifyT_eq` gives `verifyGkr` a form that runs, and `crates/dsig-keccak-gkr/tests/lean_verdicts.rs`
compares its verdicts and claims with the Rust verifier's on real proofs and on proofs with one word changed. That is a test: no theorem says
that the Rust computes `verifyGkr` on every input.

It returns the two boundary claims, `(r₀, top)` on the output table and `(ρ ++ r'_y, below)` on
the input table, which the caller discharges against the committed tables (`BinPcs`).

**Soundness** (`keccakGkr_sound`): for inputs `inp` and claimed outputs `out` of which some
instance's output is not the rounds applied to its input, every prover strategy makes the
verifier accept with both boundary claims true of the tables on at most a
`gkrErr p Y L / |S|` fraction of the challenge tuples, where
`gkrErr p Y L = (11 + p + Y) + L (46 + 3 (Y + 11) + 2) + 2 (11 + p)`.
With Keccak's 24 round constants (`keccakGkr_24round_sound`) the rounds are `keccakF`
(`Dsig.Crypto.BinaryGkrDovetail.gkrState_zero_keccakF`); `keccakGkrError b` is the bound for a
batch of `2^b` instances.
-/

namespace Dsig.Piop.KeccakGkrSound

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Crypto.BinaryGkrDovetail
open Dsig.Piop.KeccakGkrRound
open Dsig.Emit.MlDsa (roundB keccakF keccakRC ofBits ofBits_congr)

/-! ## 1. The layers in sequence -/

section Layers

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- `L` layers from layer index `k` (round constant `rcs[k]`), the first taking its `Y + 13`
challenges after `pre`. -/
def gkrRunP (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) :
    Nat → Nat → List F → Claim F → List F → Option (Claim F)
  | _, 0, _, c, _ => some c
  | k, L + 1, pre, c, q =>
    match layerV p Y (rcs.getD k 0) pv pre c (q.take (Y + 13)) with
    | none => none
    | some c' => gkrRunP p Y rcs pv (k + 1) L (pre ++ q.take (Y + 13)) c' (q.drop (Y + 13))

theorem gkrRunP_succ (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (k L : Nat) (pre : List F) (c : Claim F)
    (q₁ q₂ : List F) (h₁ : q₁.length = Y + 13) :
    gkrRunP p Y rcs pv k (L + 1) pre c (q₁ ++ q₂) =
      match layerV p Y (rcs.getD k 0) pv pre c q₁ with
      | none => none
      | some c' => gkrRunP p Y rcs pv (k + 1) L (pre ++ q₁) c' q₂ := by
  show (match layerV p Y (rcs.getD k 0) pv pre c ((q₁ ++ q₂).take (Y + 13)) with
    | none => none
    | some c' => gkrRunP p Y rcs pv (k + 1) L (pre ++ (q₁ ++ q₂).take (Y + 13)) c' ((q₁ ++ q₂).drop (Y + 13))) = _
  rw [take_append_eq q₁ q₂ _ h₁, drop_append_eq q₁ q₂ _ h₁]

theorem layerV_pt (p Y : Nat) (rc : UInt64) (pv : KeccakGkrRound.Prover F) (pre : List F) (c c' : Claim F) (q : List F)
    (hq : Y + 13 ≤ q.length) (h : layerV p Y rc pv pre c q = some c') : c'.pt.length = Y := by
  unfold layerV at h
  split at h
  · split at h
    · cases h
      simp
      omega
    · cases h
  · cases h

/-- **Soundness of the layers in sequence.**  `Fs k` is the batch of states at layer `k`
(layer `0` the output), with `Fs k = round(Fs (k+1), rcs[k])` for `k < K` (`hrel`).  Starting
from a false claim on layer `k`, for any prover strategy, `L` layers followed by any
continuation `g` (at most `|S|^b M`, and at most `(e |S|^b M + |S|^b D) / |S|` from a false
claim on layer `k + L`) count at most
`((L (46 + 3(Y+11) + 2) + e) |S|^(L(Y+13)+b) M + |S|^(L(Y+13)+b) D) / |S|`. -/
theorem gkr_sound_packed (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat) (hp : p ≤ 4)
    (rcs : List UInt64) (Fs : Nat → Nat → Nat → Bool) (K : Nat)
    (hrel : ∀ k, k < K → (fun x => roundB (Fs (k + 1) x) (rcs.getD k 0)) = Fs k)
    (pv : KeccakGkrRound.Prover F) (g : List F → Claim F → Nat) (b e M D : Nat) (hg : ∀ pl c', g pl c' ≤ S.length ^ b * M)
    (hg' : ∀ pl c', c'.pt.length = Y → ¬ holdsC p Y (bitT (Fs K)) c' →
      g pl c' * S.length ≤ e * S.length ^ b * M + S.length ^ b * D) :
    ∀ (L k : Nat) (pre : List F) (c : Claim F), k + L = K → c.pt.length = Y →
      ¬ holdsC p Y (bitT (Fs k)) c →
      cntR S (fun pl => match gkrRunP p Y rcs pv k L pre c (pl.drop pre.length) with
          | none => 0
          | some c' => g pl c') pre (L * (Y + 13)) * S.length
        ≤ (L * (46 + (3 * (Y + 11) + 2)) + e) * S.length ^ (L * (Y + 13) + b) * M
          + S.length ^ (L * (Y + 13) + b) * D
  | 0, k, pre, c, hk, hpt, hfalse => by
    simp only [Nat.zero_mul, Nat.zero_add]
    show g pre c * S.length ≤ _
    rw [Nat.add_zero] at hk
    subst hk
    exact hg' pre c hpt hfalse
  | L + 1, k, pre, c, hk, hpt, hfalse => by
    have hlen : (L + 1) * (Y + 13) = (Y + 13) + L * (Y + 13) := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, cntR_append_len]
    let live : List F → Bool := fun pl =>
      match layerV p Y (rcs.getD k 0) pv pre c (pl.drop pre.length) with
      | none => false
      | some c' => decide (holdsC p Y (bitT (Fs (k + 1))) c')
    have hfalse' : ¬ holdsC p Y (bitT (fun x => roundB (Fs (k + 1) x) (rcs.getD k 0))) c := by
      rw [hrel k (by omega)]; exact hfalse
    have h₁ : cntR S (fun pl => if live pl then 1 else 0) pre (Y + 13) * S.length
        ≤ (46 + (3 * (Y + 11) + 2)) * S.length ^ (Y + 13) := by
      rw [cntR_shift]
      have := layer_sound h2 S hS p Y hp (rcs.getD k 0) (Fs (k + 1)) pv pre c hpt hfalse'
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      congr 1
      refine cntR_congr S _ _ _ [] (fun q _ => ?_)
      simp only [List.nil_append, live, drop_append_eq pre q _ rfl, KeccakGkrRound.layerLive]
      cases layerV p Y (rcs.getD k 0) pv pre c q with
      | none => rfl
      | some c' => simp
    have key := seq_count S live (fun pl => cntR S (fun pl => match gkrRunP p Y rcs pv k (L + 1) pre c
          (pl.drop pre.length) with
        | none => 0
        | some c' => g pl c') pl (L * (Y + 13))) pre (Y + 13) (L * (Y + 13) + b)
      (46 + (3 * (Y + 11) + 2)) (L * (46 + (3 * (Y + 11) + 2)) + e) M D h₁
      (fun q _ => by
        have := cntR_le_const S (fun pl => match gkrRunP p Y rcs pv k (L + 1) pre c
            (pl.drop pre.length) with
          | none => 0
          | some c' => g pl c') (S.length ^ b * M) (L * (Y + 13)) (pre ++ q) (fun q' _ => by
            split
            · exact Nat.zero_le _
            · exact hg _ _)
        refine Nat.le_trans this (Nat.le_of_eq ?_)
        rw [Nat.pow_add]
        simp only [Nat.mul_comm, Nat.mul_assoc])
      (fun q hq hdead => by
        have hcongr : ∀ (c' : Option (Claim F)),
            layerV p Y (rcs.getD k 0) pv pre c q = c' →
            cntR S (fun pl => match gkrRunP p Y rcs pv k (L + 1) pre c (pl.drop pre.length) with
              | none => 0
              | some c' => g pl c') (pre ++ q) (L * (Y + 13))
            = cntR S (fun pl => match c' with
              | none => 0
              | some c'' => match gkrRunP p Y rcs pv (k + 1) L (pre ++ q) c''
                  (pl.drop (pre ++ q).length) with
                | none => 0
                | some c''' => g pl c''') (pre ++ q) (L * (Y + 13)) := by
          intro c' hc'
          refine cntR_congr S _ _ _ _ (fun q₂ _ => ?_)
          rw [List.append_assoc, drop_append_eq pre (q ++ q₂) _ rfl,
            gkrRunP_succ p Y rcs pv k L pre c q q₂ hq, hc', ← List.append_assoc,
            drop_append_eq (pre ++ q) q₂ _ rfl]
          cases c' <;> rfl
        cases hstep : layerV p Y (rcs.getD k 0) pv pre c q with
        | none =>
          rw [hcongr none hstep]
          have := cntR_const S 0 (L * (Y + 13)) (pre ++ q)
          simp only [Nat.zero_mul] at this
          rw [this, Nat.zero_mul]
          exact Nat.zero_le _
        | some c' =>
          rw [hcongr (some c') hstep]
          have hpt' := layerV_pt p Y (rcs.getD k 0) pv pre c c' q (by omega) hstep
          have hf' : ¬ holdsC p Y (bitT (Fs (k + 1))) c' := by
            intro h
            simp only [live, drop_append_eq pre q _ rfl, hstep] at hdead
            simp [h] at hdead
          exact gkr_sound_packed h2 S hS p Y hp rcs Fs K hrel pv g b e M D hg hg' L (k + 1)
            (pre ++ q) c' (by omega) hpt' hf')
    have he : Y + 13 + (L * (Y + 13) + b) = (Y + 13) + L * (Y + 13) + b := by omega
    have hE : 46 + (3 * (Y + 11) + 2) + (L * (46 + (3 * (Y + 11) + 2)) + e)
        = (L + 1) * (46 + (3 * (Y + 11) + 2)) + e := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [he, hE] at key
    exact key

end Layers

/-! ## 2. The input reduction -/

section Input

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- A table on the flat index `j + 2^11 x` (bit `j` of instance `x`): the order of the Rust
boundary tables (`boundary_words`, row variables first). -/
def flatS (A : Nat → Nat → F) (x : Nat) : F := A (x / 2 ^ 11) (x % 2 ^ 11)

/-- An input-reduction round `(c₀, c₂)` with `c₁ = v + c₂` (`verify_inputs_with`). -/
def iStep (pin : List F → F × F) (pre q : List F) (v x : F) : F :=
  add (pin (pre ++ q)).1 (mul x (add (add v (pin (pre ++ q)).2) (mul x (pin (pre ++ q)).2)))

def iRun (pin : List F → F × F) (pre : List F) : List F → F → List F → F
  | _, v, [] => v
  | q, v, x :: xs => iRun pin pre (q ++ [x]) (iStep pin pre q v x) xs

omit [DecidableEq F] in
theorem iRun_snoc (pin : List F → F × F) (pre : List F) (x : F) : ∀ (xs q : List F) (v : F),
    iRun pin pre q v (xs ++ [x]) = iStep pin pre (q ++ xs) (iRun pin pre q v xs) x
  | [], q, v => by simp [iRun]
  | a :: xs, q, v => by
    show iRun pin pre (q ++ [a]) (iStep pin pre q v a) (xs ++ [x]) = _
    rw [iRun_snoc pin pre x xs (q ++ [a]), List.append_assoc]
    rfl

/-- The round polynomial an input-reduction message stands for. -/
def iP (pin : List F → F × F) (pre : List F) (v0 : F) (q : List F) : UniPoly F :=
  ⟨[(pin (pre ++ q)).1, add (iRun pin pre [] v0 q) (pin (pre ++ q)).2, (pin (pre ++ q)).2]⟩

/-- **The input rounds are a standard sum-check** of round degree 2 (characteristic two). -/
theorem iRun_scRun (h2 : add (one : F) one = zero) (pin : List F → F × F) (pre : List F) (v0 : F) :
    ∀ (xs q : List F), scRun (iP pin pre v0) (fun _ => 2) q (iRun pin pre [] v0 q) xs
      = some (iRun pin pre [] v0 (q ++ xs))
  | [], q => by simp only [List.append_nil]; rfl
  | x :: xs, q => by
    have hnext : iRun pin pre [] v0 (q ++ [x]) = iStep pin pre q (iRun pin pre [] v0 q) x := by
      rw [iRun_snoc]; rfl
    have hcons : add ((iP pin pre v0 q).eval zero) ((iP pin pre v0 q).eval one) = iRun pin pre [] v0 q := by
      show add (add _ (mul zero (add _ (mul zero (add _ (mul zero zero))))))
        (add _ (mul one (add _ (mul one (add _ (mul one zero)))))) = _
      generalize iRun pin pre [] v0 q = v
      generalize (pin (pre ++ q)).1 = c0
      generalize (pin (pre ++ q)).2 = c2
      have : add (add c0 (mul zero (add (add v c2) (mul zero (add c2 (mul zero zero))))))
          (add c0 (mul one (add (add v c2) (mul one (add c2 (mul one zero))))))
          = add v (mul (add one one) (add c0 c2)) := by field_alg
      rw [this, h2, zero_mul, add_zero]
    have hev : (iP pin pre v0 q).eval x = iRun pin pre [] v0 (q ++ [x]) := by
      rw [hnext]
      show add _ (mul x (add _ (mul x (add _ (mul x zero))))) = _
      unfold iStep
      field_alg
    show (if (iP pin pre v0 q).coeffs.length ≤ 2 + 1
        ∧ add ((iP pin pre v0 q).eval zero) ((iP pin pre v0 q).eval one) = iRun pin pre [] v0 q
      then scRun (iP pin pre v0) (fun _ => 2) (q ++ [x]) ((iP pin pre v0 q).eval x) xs
      else none) = _
    rw [ite_eq_left ⟨by simp [iP], hcons⟩, hev, iRun_scRun h2 pin pre v0 xs (q ++ [x])]
    simp

/-- **The input reduction's verifier** on its `11 + p` challenges `ρ` after `pre`: the rounds,
the prover's `below` value, the check `v = w̃(ρ_row) μ̃(ρ_pack) below`, and the input claim
`(ρ ++ pt, below)`. -/
def inputV (pv : KeccakGkrRound.Prover F) (pre : List F) (c : Claim F) (ρ : List F) : Option (List F × F) :=
  if iRun pv.inp pre [] c.v ρ = mul (mul (mle c.w (ρ.take 11)) (mle c.mu (ρ.drop 11))) (pv.below (pre ++ ρ)) then
    some (ρ ++ c.pt, pv.below (pre ++ ρ))
  else none

/-- A factor reading the low `m` variables through an arbitrary table. -/
def lowF (m : Nat) (g : Nat → F) : Factor F := ⟨fun x => g (x % 2 ^ m), fun j => decide (j < m)⟩

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem lowF_valid (m : Nat) (g : Nat → F) : (lowF m g).Valid := by
  intro i hi a b _
  have hmi : m ≤ i := by simp [lowF] at hi; omega
  show g ((b + 2 ^ i * (2 * a)) % 2 ^ m) = g ((b + 2 ^ i * (2 * a + 1)) % 2 ^ m)
  rw [pow_split_ge m i hmi, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

omit [DecidableEq F] in
theorem lowF_mle (m : Nat) (g : Nat → F) (rs : List F) (hrs : m ≤ rs.length) :
    mle (lowF m g).tab rs = mle g (rs.take m) := by
  have hlen : (rs.take m).length = m := by simp; omega
  rw [← List.take_append_drop m rs, mle_low _ _ _ (fun j k hj => by
    show g ((j + 2 ^ (rs.take m).length * k) % 2 ^ m) = g (j % 2 ^ m)
    rw [hlen, Nat.add_mul_mod_self_left])]
  rw [List.take_append_drop, mle_eq_sum, mle_eq_sum]
  refine sumTo_congr _ (fun j hj => ?_)
  rw [hlen] at hj
  show mul _ (g (j % 2 ^ m)) = _
  rw [Nat.mod_eq_of_lt hj]

/-- The input table folded at the pack point `pt`, on the flat index `j + 2^11 i`. -/
def foldPt (p Y : Nat) (pt : List F) (A : Nat → Nat → F) (z : Nat) : F :=
  sumTo (fun y => mul (eqTab pt y) (A (y * 2 ^ p + z / 2 ^ 11) (z % 2 ^ 11))) (2 ^ Y)

/-- The summand of the input reduction: `w(j) μ(i) Ã_pt(j, i)`. -/
def inTerms (p Y : Nat) (c : Claim F) (A : Nat → Nat → F) : List (Term F) :=
  [(one, [lowF 11 c.w, wF 11 c.mu, Factor.full (foldPt p Y c.pt A)])]

omit [DecidableEq F] in
theorem inTerms_valid (p Y : Nat) (c : Claim F) (A : Nat → Nat → F) : TermsValid (inTerms p Y c A) := by
  intro t ht f hf
  simp only [inTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lowF_valid 11 c.w
  · exact wF_valid 11 c.mu
  · exact Factor.full_valid _

omit [DecidableEq F] in
theorem inTerms_deg (p Y : Nat) (c : Claim F) (A : Nat → Nat → F) :
    ∀ t, t ∈ inTerms p Y c A → ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [inTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  by_cases h : i < 11
  · have h' : ¬ 11 ≤ i := by omega
    simp [termDeg, lowF, wF, Factor.full, h, h']
  · have h' : 11 ≤ i := by omega
    simp [termDeg, lowF, wF, Factor.full, h, h']

omit [DecidableEq F] in
theorem inTerms_cubeSum (p Y : Nat) (c : Claim F) (A : Nat → Nat → F) :
    cubeSum (inTerms p Y c A) (11 + p) = clSum (2 ^ p) Y c.mu c.pt c.w A := by
  unfold cubeSum clSum
  rw [sumTo_flat, sum_swap2 (eqTab c.pt) c.mu]
  refine sumTo_congr _ (fun i _ => ?_)
  rw [sum_swap2 (eqTab c.pt) c.w, ← sumTo_mul_left]
  refine sumTo_congr _ (fun j hj => ?_)
  obtain ⟨h1, h2⟩ := mod_div_split 11 j i hj
  simp only [inTerms, evalTerms, prodAt, lowF, wF, Factor.full, foldPt, h1, h2]
  have e : sumTo (fun y => mul (eqTab c.pt y) (A (y * 2 ^ p + i) j)) (2 ^ Y)
      = sumTo (fun y => mul (eqTab c.pt y) (A (y * 2 ^ p + i) j)) (2 ^ Y) := rfl
  field_alg

omit [DecidableEq F] in
theorem mle_foldPt (p Y : Nat) (pt ρ : List F) (A : Nat → Nat → F) (hpt : pt.length = Y) (hρ : ρ.length = 11 + p) :
    mle (foldPt p Y pt A) ρ = mle (flatS A) (ρ ++ pt) := by
  rw [mle_append_sum, mle_eq_sum, hρ, hpt]
  unfold foldPt
  rw [← sum_swap2 (eqTab pt) (eqTab ρ)]
  refine sumTo_congr _ (fun y _ => congrArg (mul (eqTab pt y)) (sumTo_congr _ (fun z _ => congrArg (mul (eqTab ρ z)) ?_)))
  unfold flatS
  have e1 : z + 2 ^ (11 + p) * y = z + 2 ^ 11 * (2 ^ p * y) := by rw [Nat.pow_add, Nat.mul_assoc]
  rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 11), Nat.add_mul_mod_self_left, Nat.mul_comm y,
    Nat.add_comm (2 ^ p * y)]

/-- **Soundness of the input reduction.**  If the claim handed to it is false of the input
table `A`, the challenges `ρ` on which it accepts with an input value that is the input
table's extension at `ρ ++ pt` are at most a `2 (11 + p) / |S|` fraction. -/
theorem input_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat)
    (A : Nat → Nat → F) (pv : KeccakGkrRound.Prover F) (pre : List F) (c : Claim F) (hpt : c.pt.length = Y)
    (hfalse : ¬ holdsC p Y A c) :
    cntR S (fun pl => match inputV pv pre c (pl.drop pre.length) with
        | none => 0
        | some r => if r.2 = mle (flatS A) r.1 then 1 else 0) pre (11 + p) * S.length
      ≤ (11 + p) * 2 * S.length ^ (11 + p) := by
  have hc0 : c.v ≠ cubeSum (inTerms p Y c A) (11 + p) := by
    rw [inTerms_cubeSum]; exact hfalse
  have hsc := sumcheck_terms_count S hS (11 + p) 2 (inTerms p Y c A) (inTerms_valid p Y c A)
    (inTerms_deg p Y c A) (iP pv.inp pre c.v) c.v hc0
  rw [cntR_shift]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cntR_mono S _ _ _ [] (fun ρ hρ => ?_))) hsc
  simp only [List.nil_append, drop_append_eq pre ρ _ rfl]
  by_cases hchk : iRun pv.inp pre [] c.v ρ
      = mul (mul (mle c.w (ρ.take 11)) (mle c.mu (ρ.drop 11))) (pv.below (pre ++ ρ))
  · have hV : inputV pv pre c ρ = some (ρ ++ c.pt, pv.below (pre ++ ρ)) := by
      unfold inputV; rw [ite_eq_left hchk]
    rw [hV]
    dsimp only
    by_cases hb : pv.below (pre ++ ρ) = mle (flatS A) (ρ ++ c.pt)
    · rw [ite_eq_left hb]
      have hrun := iRun_scRun h2 pv.inp pre c.v ρ []
      simp only [List.nil_append] at hrun
      have hrun' : scRun (iP pv.inp pre c.v) (fun _ => 2) [] c.v ρ = some (iRun pv.inp pre [] c.v ρ) := hrun
      have hev : iRun pv.inp pre [] c.v ρ = evalMle (inTerms p Y c A) ρ := by
        rw [hchk, hb]
        simp only [inTerms, evalMle, prodMle, Factor.full]
        rw [lowF_mle 11 c.w ρ (by omega), wF_mle 11 c.mu ρ (by omega),
          mle_foldPt p Y c.pt ρ A hpt hρ]
        field_alg
      simp [hrun', hev]
    · rw [ite_eq_right hb]; exact Nat.zero_le _
  · have hV : inputV pv pre c ρ = none := by
      unfold inputV; rw [ite_eq_right hchk]
    rw [hV]
    exact Nat.zero_le _

end Input

/-! ## 3. The random output point -/

section Top

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The first claim (`Row::Top` in `verifier.rs`): place weights `eq(r_pack, ·)`, pack point
`r_y`, position weights `eq(r_row, ·)` on the 1600 state rows (`eq_prefix_1600`), the prover's
`top` value. -/
def topClaimP (p : Nat) (pv : KeccakGkrRound.Prover F) (r0 : List F) : Claim F :=
  ⟨eqTab ((r0.drop 11).take p), r0.drop (11 + p), topW (r0.take 11), pv.top r0⟩

omit [DecidableEq F] in
/-- The first claim's sum is the output table's extension at `r₀`. -/
theorem top_clSum (p Y : Nat) (o : Nat → Nat → Bool) (r0 : List F) (hr : r0.length = 11 + p + Y) :
    clSum (2 ^ p) Y (eqTab ((r0.drop 11).take p)) (r0.drop (11 + p)) (topW (r0.take 11)) (bitT o)
      = mle (flatS (bitT o)) r0 := by
  have ha : (r0.take (11 + p)).length = 11 + p := by simp; omega
  have hb : (r0.drop (11 + p)).length = Y := by simp; omega
  have h11 : (r0.take 11).length = 11 := by simp; omega
  rw [show mle (flatS (bitT o)) r0 = mle (flatS (bitT o)) (r0.take (11 + p) ++ r0.drop (11 + p)) by
    rw [List.take_append_drop]]
  rw [mle_append_sum, ha, hb]
  unfold clSum
  refine sumTo_congr _ (fun y _ => congrArg (mul (eqTab (r0.drop (11 + p)) y)) ?_)
  rw [sumTo_flat 11 p]
  refine sumTo_congr _ (fun i _ => ?_)
  rw [← sumTo_mul_left]
  refine sumTo_congr _ (fun j hj => ?_)
  have happ := eqTab_append (r0.take 11) ((r0.drop 11).take p) j i (by rw [h11]; exact hj)
  rw [h11] at happ
  rw [List.take_add, happ]
  unfold flatS
  have e1 : j + 2 ^ 11 * i + 2 ^ (11 + p) * y = j + 2 ^ 11 * (i + 2 ^ p * y) := by
    rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 11), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.mul_comm y, Nat.add_comm (2 ^ p * y)]
  unfold topW bitT
  by_cases h : j < 1600
  · simp only [h, ite_true]; field_alg
  · simp only [h, ite_false]; field_alg

/-- **The random output point.**  If the computed outputs `Ft` and the claimed outputs `o`
differ at a bit of an instance of the batch, the output points `r₀` on which the first claim is
true of `Ft` while the prover's value is the extension of `o` are at most an
`(11 + p + Y) / |S|` fraction. -/
theorem top_countP (S : List F) (hS : S.Nodup) (p Y : Nat) (Ft o : Nat → Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 1600 ∧ Ft x j ≠ o x j) (pv : KeccakGkrRound.Prover F) :
    cntR S (fun r0 => if decide (holdsC p Y (bitT Ft) (topClaimP p pv r0)
        ∧ pv.top r0 = mle (flatS (bitT o)) r0) then 1 else 0) [] (11 + p + Y) * S.length
      ≤ (11 + p + Y) * S.length ^ (11 + p + Y) := by
  obtain ⟨x, j, hx, hj, hne⟩ := hdiff
  have hne' : ∃ z, z < 2 ^ (11 + p + Y) ∧
      (fun z => sub (flatS (bitT Ft) z) (flatS (bitT o) z) : Nat → F) z ≠ zero := by
    refine ⟨j + 2 ^ 11 * x, ?_, ?_⟩
    · have : 2 ^ 11 * x + 2 ^ 11 ≤ 2 ^ 11 * 2 ^ (p + Y) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_assoc, Nat.pow_add]; omega
    · show sub (flatS (bitT Ft) _) (flatS (bitT o) _) ≠ zero
      unfold flatS bitT
      have hj' : j < 2 ^ 11 := by omega
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 11), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj',
        Nat.zero_add, Nat.mod_eq_of_lt hj', ite_eq_left hj, ite_eq_left hj]
      exact fun h => hne (bitVal_inj _ _ (LawfulCommRing.eq_of_sub_eq_zero h))
  have hz := mle_zero_count S hS _ (11 + p + Y) hne'
  rw [filter_length_eq_cntR] at hz
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cntR_mono S _ _ _ [] (fun q hq => ?_))) hz
  simp only [List.nil_append]
  by_cases hb : holdsC p Y (bitT Ft) (topClaimP p pv q) ∧ pv.top q = mle (flatS (bitT o)) q
  · have h1 := hb.1
    unfold holdsC topClaimP at h1
    simp only [] at h1
    rw [top_clSum p Y Ft q hq] at h1
    have : mle (fun z => sub (flatS (bitT Ft) z) (flatS (bitT o) z) : Nat → F) q = zero := by
      rw [mle_sub, ← h1, ← hb.2, sub_self]
    simp [hb, this]
  · simp [hb]

end Top

/-! ## 4. The whole verifier and its soundness -/

section Main

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **The verifier** (`verify_with_r0` in the packed mode, a variant without checkpoint): the
output point (`11 + p + Y` challenges), `rcs.length` layers (`Y + 13` each), the input reduction
(`11 + p`); the boundary claims `(r₀, top)` on the output table and `(point, below)` on the
input table. -/
def verifyGkr (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (q : List F) :
    Option (List F × F × List F × F) :=
  match gkrRunP p Y rcs pv 0 rcs.length (q.take (11 + p + Y)) (topClaimP p pv (q.take (11 + p + Y)))
      ((q.drop (11 + p + Y)).take (rcs.length * (Y + 13))) with
  | none => none
  | some c =>
    match inputV pv (q.take (11 + p + Y + rcs.length * (Y + 13))) c
        ((q.drop (11 + p + Y + rcs.length * (Y + 13))).take (11 + p)) with
    | none => none
    | some r => some (q.take (11 + p + Y), pv.top (q.take (11 + p + Y)), r.1, r.2)

/-- The verifier accepts and both boundary claims are true of the committed tables `outT`, `inT`
(what the `BinPcs` opening then establishes). -/
def acceptsGkr (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (inT outT : Nat → Nat → F)
    (q : List F) : Bool :=
  match verifyGkr p Y rcs pv q with
  | none => false
  | some r => decide (r.2.1 = mle (flatS outT) r.1 ∧ r.2.2.2 = mle (flatS inT) r.2.2.1)

/-- The number of challenges. -/
def gkrLen (p Y L : Nat) : Nat := (11 + p + Y) + (L * (Y + 13) + (11 + p))

/-- The error numerator: the output point, the layers, the input reduction. -/
def gkrErr (p Y L : Nat) : Nat := (11 + p + Y) + (L * (46 + (3 * (Y + 11) + 2)) + (11 + p) * 2)

theorem verifyGkr_split (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (r0 lay inch : List F)
    (h0 : r0.length = 11 + p + Y) (h1 : lay.length = rcs.length * (Y + 13)) (h3 : inch.length = 11 + p) :
    verifyGkr p Y rcs pv (r0 ++ lay ++ inch) =
      match gkrRunP p Y rcs pv 0 rcs.length r0 (topClaimP p pv r0) lay with
      | none => none
      | some c =>
        match inputV pv (r0 ++ lay) c inch with
        | none => none
        | some r => some (r0, pv.top r0, r.1, r.2) := by
  have e0 : (r0 ++ lay ++ inch).take (11 + p + Y) = r0 := by
    rw [List.append_assoc, take_append_eq r0 _ _ h0]
  have e1 : ((r0 ++ lay ++ inch).drop (11 + p + Y)).take (rcs.length * (Y + 13)) = lay := by
    rw [List.append_assoc, drop_append_eq r0 _ _ h0, take_append_eq lay _ _ h1]
  have e2 : (r0 ++ lay ++ inch).take (11 + p + Y + rcs.length * (Y + 13)) = r0 ++ lay := by
    rw [take_append_eq (r0 ++ lay) _ _ (by simp [h0, h1])]
  have e3 : ((r0 ++ lay ++ inch).drop (11 + p + Y + rcs.length * (Y + 13))).take (11 + p) = inch := by
    rw [drop_append_eq (r0 ++ lay) _ _ (by simp [h0, h1]), List.take_of_length_le (by omega)]
  unfold verifyGkr
  rw [e0, e1, e2, e3]

theorem acceptsGkr_split (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (inT outT : Nat → Nat → F)
    (r0 lay inch : List F) (h0 : r0.length = 11 + p + Y) (h1 : lay.length = rcs.length * (Y + 13))
    (h3 : inch.length = 11 + p) :
    acceptsGkr p Y rcs pv inT outT (r0 ++ lay ++ inch) =
      match gkrRunP p Y rcs pv 0 rcs.length r0 (topClaimP p pv r0) lay with
      | none => false
      | some c =>
        match inputV pv (r0 ++ lay) c inch with
        | none => false
        | some r => decide (pv.top r0 = mle (flatS outT) r0 ∧ r.2 = mle (flatS inT) r.1) := by
  unfold acceptsGkr
  rw [verifyGkr_split p Y rcs pv r0 lay inch h0 h1 h3]
  cases gkrRunP p Y rcs pv 0 rcs.length r0 (topClaimP p pv r0) lay with
  | none => rfl
  | some c =>
    dsimp only
    cases inputV pv (r0 ++ lay) c inch with
    | none => rfl
    | some r => rfl

theorem verifyGkr_top (p Y : Nat) (rcs : List UInt64) (pv : KeccakGkrRound.Prover F) (q : List F)
    (r : List F × F × List F × F) (h : verifyGkr p Y rcs pv q = some r) :
    r.1 = q.take (11 + p + Y) ∧ r.2.1 = pv.top (q.take (11 + p + Y)) := by
  unfold verifyGkr at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩

/-- **Soundness of the batched GKR** for any list of round constants (GKR order).  If some
instance `x < 2^(p+Y)` of the batch has a claimed output bit that is not the rounds applied to
its input, then for every prover strategy the challenge tuples on which the verifier accepts
with both boundary claims true of the tables are at most a `gkrErr p Y L / |S|` fraction. -/
theorem keccakGkr_sound_rcs (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat) (hp : p ≤ 4)
    (rcs : List UInt64) (inp out : Nat → Nat → Bool)
    (hdiff : ∃ x j, x < 2 ^ (p + Y) ∧ j < 1600 ∧ gkrState rcs (inp x) 0 j ≠ out x j)
    (pv : KeccakGkrRound.Prover F) :
    ((tuples S (gkrLen p Y rcs.length)).filter (acceptsGkr p Y rcs pv (bitT inp) (bitT out))).length * S.length
      ≤ gkrErr p Y rcs.length * S.length ^ gkrLen p Y rcs.length := by
  let Fs : Nat → Nat → Nat → Bool := fun k x => gkrState rcs (inp x) k
  have hrel : ∀ k, k < rcs.length → (fun x => roundB (Fs (k + 1) x) (rcs.getD k 0)) = Fs k := by
    intro k hk; funext x; exact (gkrState_succ rcs (inp x) k hk).symm
  have hlast : Fs rcs.length = inp := by funext x; exact gkrState_len rcs (inp x)
  rw [filter_length_eq_cntR]
  unfold gkrLen gkrErr
  rw [cntR_append_len]
  let ind : List F → Nat := fun q => if acceptsGkr p Y rcs pv (bitT inp) (bitT out) q then 1 else 0
  let g : List F → Claim F → Nat := fun pl c' => cntR S (fun pl' => match inputV pv pl c' (pl'.drop pl.length) with
    | none => 0
    | some r => if r.2 = mle (flatS (bitT inp)) r.1 then 1 else 0) pl (11 + p)
  have key := seq_count S (fun r0 => decide (holdsC p Y (bitT (Fs 0)) (topClaimP p pv r0)
      ∧ pv.top r0 = mle (flatS (bitT out)) r0))
    (fun r0 => cntR S ind r0 (rcs.length * (Y + 13) + (11 + p))) [] (11 + p + Y)
    (rcs.length * (Y + 13) + (11 + p)) (11 + p + Y) (rcs.length * (46 + (3 * (Y + 11) + 2)) + (11 + p) * 2) 1 0
    (by
      have := top_countP S hS p Y (Fs 0) out hdiff pv
      simpa using this)
    (fun q _ => by
      have := cntR_le_const S ind 1 (rcs.length * (Y + 13) + (11 + p)) ([] ++ q)
        (fun q' _ => by show (if _ then 1 else 0) ≤ 1; split <;> simp)
      simpa using this)
    (fun r0 hr0 hdead => by
      simp only [List.nil_append] at hdead ⊢
      by_cases htop : pv.top r0 = mle (flatS (bitT out)) r0
      · have hc0 : ¬ holdsC p Y (bitT (Fs 0)) (topClaimP p pv r0) := by
          intro h; simp [h, htop] at hdead
        rw [cntR_append_len]
        have hcg : cntR S (fun pl => cntR S ind pl (11 + p)) r0 (rcs.length * (Y + 13))
            = cntR S (fun pl => match gkrRunP p Y rcs pv 0 rcs.length r0 (topClaimP p pv r0)
                (pl.drop r0.length) with
              | none => 0
              | some c' => g pl c') r0 (rcs.length * (Y + 13)) := by
          refine cntR_congr S _ _ _ r0 (fun lay hlay => ?_)
          rw [drop_append_eq r0 lay _ rfl]
          cases hgr : gkrRunP p Y rcs pv 0 rcs.length r0 (topClaimP p pv r0) lay with
          | none =>
            have h0' : cntR S ind (r0 ++ lay) (11 + p) = cntR S (fun _ => 0) (r0 ++ lay) (11 + p) :=
              cntR_congr S _ _ _ _ (fun inch hinch => by
                show (if acceptsGkr p Y rcs pv (bitT inp) (bitT out) (r0 ++ lay ++ inch) then 1 else 0) = 0
                rw [acceptsGkr_split p Y rcs pv _ _ r0 lay inch hr0 hlay hinch, hgr]
                rfl)
            rw [h0', cntR_const]
            simp
          | some c' =>
            show _ = cntR S (fun pl' => match inputV pv (r0 ++ lay) c' (pl'.drop (r0 ++ lay).length) with
              | none => 0
              | some r => if r.2 = mle (flatS (bitT inp)) r.1 then 1 else 0) (r0 ++ lay) (11 + p)
            refine cntR_congr S _ _ _ _ (fun inch hinch => ?_)
            show (if acceptsGkr p Y rcs pv (bitT inp) (bitT out) (r0 ++ lay ++ inch) then 1 else 0) = _
            rw [acceptsGkr_split p Y rcs pv _ _ r0 lay inch hr0 hlay hinch, hgr,
              drop_append_eq (r0 ++ lay) inch _ rfl]
            dsimp only
            obtain ⟨X, hX⟩ : ∃ X, inputV pv (r0 ++ lay) c' inch = X := ⟨_, rfl⟩
            simp only [hX]
            cases X with
            | none => rfl
            | some r => simp [htop]
        rw [hcg]
        have := gkr_sound_packed h2 S hS p Y hp rcs Fs rcs.length hrel pv g (11 + p) ((11 + p) * 2) 1 0
          (fun pl c' => by
            have := cntR_le_const S (fun pl' => match inputV pv pl c' (pl'.drop pl.length) with
              | none => 0
              | some r => if r.2 = mle (flatS (bitT inp)) r.1 then 1 else 0) 1 (11 + p) pl
              (fun q' _ => by
                split
                · exact Nat.zero_le _
                · split <;> simp)
            simpa using this)
          (fun pl c' hpt' hf' => by
            rw [hlast] at hf'
            have := input_sound h2 S hS p Y (bitT inp) pv pl c' hpt' hf'
            simpa using this)
          rcs.length 0 r0 (topClaimP p pv r0) (by omega) (by simp [topClaimP]; omega) hc0
        simpa using this
      · have hz : cntR S ind r0 (rcs.length * (Y + 13) + (11 + p)) = 0 := by
          have := cntR_le_const S ind 0 (rcs.length * (Y + 13) + (11 + p)) r0 (fun rest hrest => by
            show (if acceptsGkr p Y rcs pv (bitT inp) (bitT out) (r0 ++ rest) then 1 else 0) ≤ 0
            cases hacc : acceptsGkr p Y rcs pv (bitT inp) (bitT out) (r0 ++ rest) with
            | false => simp
            | true =>
              exfalso
              unfold acceptsGkr at hacc
              cases hv : verifyGkr p Y rcs pv (r0 ++ rest) with
              | none => rw [hv] at hacc; cases hacc
              | some r =>
                rw [hv] at hacc
                have ht := verifyGkr_top p Y rcs pv (r0 ++ rest) r hv
                rw [take_append_eq r0 rest _ hr0] at ht
                have hm := (of_decide_eq_true hacc).1
                rw [ht.1, ht.2] at hm
                exact htop hm)
          simpa using this
        rw [hz, Nat.zero_mul]
        exact Nat.zero_le _)
  simpa [Nat.add_assoc] using key

end Main

/-! ## 5. Keccak-f[1600] -/

/-- The 24 rounds of the bit-level transition `θ → ρ → π → χ → ι` (`roundB`) in GKR order are
the FIPS 202 permutation `keccakF` (`Dsig.Emit.MlDsa.keccakF`, `keccakRC.foldl keccakRound`). -/
theorem keccakF1600_steps_eq_reference (inp : Nat → Bool) :
    ofBits (gkrState keccakRCgkr inp 0) = keccakF (ofBits inp) :=
  gkrState_zero_keccakF inp

/-- The permutation of the all-zero state, lane `x + 5 y` (the Keccak team's
`KeccakF-1600-IntermediateValues.txt`, also asserted against `dsig_field::keccak::keccak_p`
by `crates/dsig-keccak-gkr/tests/lean_conformance.rs`). -/
def keccakFZeroKat : Array UInt64 := #[
  0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D, 0x8B284E056253D057,
  0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76, 0xAD30A6F71B19059C, 0x30935AB7D08FFC64,
  0xEB5AA93F2317D635, 0xA9A6E6260D712103, 0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F,
  0x05E5635A21D9AE61, 0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
  0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B, 0xEAF1FF7B5CECA249]

/-- **The reference vector**, by kernel evaluation of `keccakF`. -/
theorem keccakF_zero_kat : keccakF Dsig.Emit.MlDsa.zeroState = keccakFZeroKat := by
  decide +kernel

/-- **The 24 rounds of the GKR compute the vector**: the bit-level transition from the zero
state reaches the reference output. -/
theorem gkrState_zero_kat : ofBits (gkrState keccakRCgkr (fun _ => false) 0) = keccakFZeroKat := by
  rw [keccakF1600_steps_eq_reference, ← keccakF_zero_kat]
  congr 1

section Keccak24

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The error numerator for a batch of `2^b` instances of `Keccak24`
(`p = min(4, b)` pack variables, `Y = b - p`). -/
def keccakGkrError (b : Nat) : Nat := gkrErr (min 4 b) (b - min 4 b) 24

theorem keccakGkrError_eq (b : Nat) : keccakGkrError b = if b < 4 then 1977 + 3 * b else 1697 + 73 * b := by
  unfold keccakGkrError gkrErr
  by_cases h : b < 4
  · rw [ite_eq_left h, Nat.min_eq_right (by omega), show b - b = 0 by omega]; omega
  · rw [ite_eq_right h, Nat.min_eq_left (by omega)]; omega

/-- **`keccakGkr_24round_sound`.**  For a batch of `2^(p+Y)` input states (`p ≤ 4`), if any
instance's claimed output is not `keccakF` of its input, then for every prover strategy the
challenge tuples on which the 24-layer verifier accepts with both boundary claims true of the
committed input and output tables are at most a `gkrErr p Y 24 / |S|` fraction
(`= keccakGkrError (p + Y) / |S|` for `p = min(4, p + Y)`). -/
theorem keccakGkr_24round_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup) (p Y : Nat)
    (hp : p ≤ 4) (inp out : Nat → Nat → Bool)
    (hdiff : ∃ x, x < 2 ^ (p + Y) ∧ ofBits (out x) ≠ keccakF (ofBits (inp x)))
    (pv : KeccakGkrRound.Prover F) :
    ((tuples S (gkrLen p Y 24)).filter (acceptsGkr p Y keccakRCgkr pv (bitT inp) (bitT out))).length * S.length
      ≤ gkrErr p Y 24 * S.length ^ gkrLen p Y 24 := by
  obtain ⟨x, hx, hne⟩ := hdiff
  have hbit : ∃ x j, x < 2 ^ (p + Y) ∧ j < 1600 ∧ gkrState keccakRCgkr (inp x) 0 j ≠ out x j := by
    refine Classical.byContradiction (fun hall => hne ?_)
    have heq : ∀ j, j < 1600 → out x j = gkrState keccakRCgkr (inp x) 0 j := by
      intro j hj
      exact Classical.byContradiction (fun h => hall ⟨x, j, hx, hj, fun h' => h h'.symm⟩)
    rw [ofBits_congr _ _ heq, keccakF1600_steps_eq_reference]
  have := keccakGkr_sound_rcs h2 S hS p Y hp keccakRCgkr inp out hbit pv
  rw [keccakRCgkr_length] at this
  exact this

end Keccak24

/-! ## 6. Teeth -/

/-- **A forged chi product is caught by the projection.**  The pack polynomial of a prover
that drops chi's negation, `e(1) e(a) + e(b) e(c)`, projects to `a ⊕ (b ∧ c)`, not to chi's
`a ⊕ (¬b ∧ c)`: on the pack with `a = 0`, `b = 0`, `c` the first place, the two differ in place
`0`.  Its polynomial is therefore not `trueU`, and `product_roots` bounds the `s` at which it
still meets the true pack sum. -/
#tooth tooth_forged_chi_product :
    (Dsig.Piop.KeccakRmfe.project (Dsig.Piop.KeccakRmfe.clmul (Dsig.Piop.KeccakRmfe.embed 0xffff)
        (Dsig.Piop.KeccakRmfe.embed 0) ^^^ Dsig.Piop.KeccakRmfe.clmul (Dsig.Piop.KeccakRmfe.embed 0)
        (Dsig.Piop.KeccakRmfe.embed 1))).testBit 0 = false ∧
    (Dsig.Piop.KeccakRmfe.project (Dsig.Piop.KeccakRmfe.clmul (Dsig.Piop.KeccakRmfe.embed 0xffff)
        (Dsig.Piop.KeccakRmfe.embed 0) ^^^ Dsig.Piop.KeccakRmfe.clmul (Dsig.Piop.KeccakRmfe.embed (0 ^^^ 0xffff))
        (Dsig.Piop.KeccakRmfe.embed 1))).testBit 0 = true := by
  decide +kernel

/-- **A wrong round constant is a false claim.**  From the zero state, round 24's constant and
round 23's give different bits at position `0` of lane `0`, so the claim `A(0, 0) = v` true of
one round's output is false of the other's, and `layer_sound` applies to it. -/
#tooth tooth_wrong_round_constant :
    roundB (fun _ => false) (keccakRC[23]!) 0 ≠ roundB (fun _ => false) (keccakRC[22]!) 0 := by
  decide +kernel

/-- **The projection alone does not pin the product polynomial.**  For the claim on place `0`
(`μ = e₀`, the top claim of a batch of one) the functional `π` reads coefficient `0` only, so
every `U` agreeing with `trueU` there passes the product check: the evaluation at `s`, with its
46-root bound, carries the step. -/
#tooth tooth_projection_reads_one_coefficient :
    ∀ {F : Type} [LawfulCommRing F] (c : Nat),
      proj 1 (fun i => if i = 0 then (one : F) else zero) c = if c = 0 then one else zero := by
  intro F _ c
  show add zero (mul one (bitVal ((1 : Nat).testBit c))) = _
  cases c with
  | zero => simp [bitVal, zero_add, mul_one]
  | succ c =>
    have : (1 : Nat).testBit (c + 1) = false := by
      rw [Nat.testBit_succ]; simp
    simp [this, bitVal, zero_add, mul_zero]

#assert_std_axioms gkrRunP_succ layerV_pt gkr_sound_packed iRun_snoc iRun_scRun lowF_valid lowF_mle
  inTerms_cubeSum mle_foldPt input_sound top_clSum top_countP verifyGkr_split keccakGkr_sound_rcs
  keccakF1600_steps_eq_reference keccakF_zero_kat gkrState_zero_kat keccakGkrError_eq keccakGkr_24round_sound
  tooth_forged_chi_product tooth_wrong_round_constant tooth_projection_reads_one_coefficient

end Dsig.Piop.KeccakGkrSound
