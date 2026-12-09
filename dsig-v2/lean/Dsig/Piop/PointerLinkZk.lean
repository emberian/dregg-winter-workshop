/-
# `Dsig.Piop.PointerLinkZk` — soundness of the hiding pointer link `PointerLinkZkCo`

`crates/dsig-slab/src/pointer_link_zk.rs` runs the relation of `PointerLinkCo` as one masked
sum-check over the entry variables `j`, the host lanes `u` and a blinding variable `b`, of

  `F = Σ_k E_k(u) (1 + b) [ Σ_p μ_kp en_kp (Π_i ra_kpi(j_i, u) M(j) + eq(j, 0) V_kp)`
  `                          + λ eq(j, 0) Σ_{p,i} α_kpi ẽ_kpi(s_i, u) ẽ_kpi(1 + s_i, u) ]`

with the **public** claim `H = λ Σ_{k,p,i} α_kpi π_{w_i}(s_i)`. Every coin (`τ_b`, `γ`, `τ_k`,
`μ_k`, `α_k`, the mirror point `s`, `λ`) is drawn after the commitment and before the prover's
first message, so there is no prover value for a coin to be drawn too early against (the coin
order flaw of the transparent link has no analogue here).

## What is covered

* `hostBracketRs_eq`, `linkClaimRs_eq`: Rust `host_bracket` (per-port blocks
  `[en, coords, chunk@r, chunk@s, chunk@(1+s)]`) and `link_claim` equal the model bracket and
  `λ Σ α π` (characteristic 2).
* `fused_sum_identity`: on the data half (`b = 0`; at `b = 1` the weight `1 + b` vanishes), the
  cube sum of `F` minus `H` is `(Σ_j access(j) M(j) + rv) + λ O`, with `access`, `rv` the
  transparent link's sums and `O = Σ_q α_q Σ_u eq(τ, u) (ẽ(s) ẽ(1 + s) - π(s))` the batched mirror
  defect at `s`. In characteristic 2, `+ rv` is `- rv`: the first part is `index_sum_sub_rv`'s
  lookup defect.
* `zk_mirror_rejects`: if a chunk of some lane (enabled or not) is not one-hot, the combined defect
  `L + λ O` vanishes on at most a `(2 w_i + m_k + Q + 1) / |S|` fraction of `(s, τ, α, λ)`,
  **whatever** `L` is (any function of the row points and of the coins not counted).
* `zk_lookup_rejects`: if every chunk is one-hot, `O = 0` at every coin and the combined defect is
  the lookup defect, which vanishes on at most `(6 + C + m_k + P) / |S|` of `(τ_b, γ, τ, μ)` when an
  enabled port misreads (`lookup_link_rejects`).
* Falsifiers over `GF(2)`: without `λ` (or at `λ = 0`) a weight-three chunk whose lookup sums
  balance is accepted; with `λ = 1` it is rejected.

The masked sum-check itself is not modelled: with a false public claim, its acceptance is bounded
by sum-check soundness (`sumcheck_sound`, degrees `2`, `max(d + 2, 3)`, `d + 3`) composed with the
mask's soundness, which is the ZK spine's lemma, not this file's. **Hiding is out of scope**: the
blinding values, the `eq(σ, ·)` spanning check and the linear sum-check over the table are the
`Dsig.Crypto.ZkSpine` hypotheses and are not stated here.

## Deviations

* Hosts are flattened into slots: lookup slots `s < P` (one per host and port, host-major as the
  Rust draws `μ`) and mirror slots `q < Q` (one per host, port and chunk), each with its host's
  row point. `E_k(u) = eq(τ_k, u_lo) eq(u_hi, 0)` summed over the common lanes is `Σ_{u < 2^{L_k}}
  eq(τ_k, u)`, the ragged embedding; the model sums each host over its own lanes.
* The counts are over one block of coins with the others fixed arbitrarily (a bound for every
  value of the other coins, hence for the product distribution).
-/
import Dsig.Piop.PointerLinkRust

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. The Rust forms -/

section RustZk

variable {R : Type} [LawfulIntegralDomain R]

/-- `host_bracket(v, m, c0)` for one host with `np` ports: port `p`'s block of `v` is
`t = v[p·pp .. (p+1)·pp]`, `pp = 1 + nc + 3d`, read as `t[0] = en`, `t[1..1+nc]` the
coordinates, `t[1+nc+i]` chunk `i` at `r`, `t[1+nc+d+i]` at `s`, `t[1+nc+2d+i]` at `1 + s`. -/
def hostBracketRs (np nc d : Nat) (mu alpha gamma : List R) (lam : R) (v : List R) (m c0 : R) : R :=
  let pp := 1 + nc + 3 * d
  let step := fun (st : R × R) (p : Nat) =>
    let t := (v.drop (p * pp)).take pp
    let val := (((t.drop 1).take nc).zip gamma).foldl (fun a xg => add a (mul xg.2 xg.1)) zero
    let prod := (List.range d).foldl (fun a i => mul a (t.getD (1 + nc + i) zero)) one
    let acc := add st.1 (mul (mul (mu.getD p zero) (t.getD 0 zero)) (add (mul prod m) (mul c0 val)))
    let oh := (List.range d).foldl (fun a i => add a (mul (mul (alpha.getD (p * d + i) zero)
      (t.getD (1 + nc + d + i) zero)) (t.getD (1 + nc + 2 * d + i) zero))) st.2
    (acc, oh)
  let st := (List.range np).foldl step (zero, zero)
  add st.1 (mul (mul c0 lam) st.2)

/-- The model bracket of one host. -/
def hostBracketModel (np d : Nat) (mu en V prod : Nat → R) (alpha es e1s : Nat → Nat → R)
    (lam m c0 : R) : R :=
  add (sumTo (fun p => mul (mul (mu p) (en p)) (add (mul (prod p) m) (mul c0 (V p)))) np)
    (mul (mul c0 lam) (sumTo (fun p => sumTo (fun i => mul (mul (alpha p i) (es p i)) (e1s p i)) d) np))

theorem getD_block {α : Type} (v : List α) (z : α) (p pp o : Nat) (h : o < pp) :
    ((v.drop (p * pp)).take pp).getD o z = v.getD (p * pp + o) z := by
  rw [getD_take' _ _ _ _ h, getD_drop']

/-- **`host_bracket` is the model bracket.** -/
theorem hostBracketRs_eq (np nc d : Nat) (mu alpha gamma : List R) (lam : R) (v : List R) (m c0 : R)
    (hγ : nc ≤ gamma.length) :
    hostBracketRs np nc d mu alpha gamma lam v m c0
      = hostBracketModel np d (fun p => mu.getD p zero) (fun p => v.getD (p * (1 + nc + 3 * d)) zero)
          (fun p => linComb zero ((v.drop (p * (1 + nc + 3 * d) + 1)).take nc) gamma)
          (fun p => prodTo (fun i => v.getD (p * (1 + nc + 3 * d) + (1 + nc + i)) zero) d)
          (fun p i => alpha.getD (p * d + i) zero)
          (fun p i => v.getD (p * (1 + nc + 3 * d) + (1 + nc + d + i)) zero)
          (fun p i => v.getD (p * (1 + nc + 3 * d) + (1 + nc + 2 * d + i)) zero) lam m c0 := by
  let pp := 1 + nc + 3 * d
  let tt : Nat → List R := fun p => (v.drop (p * pp)).take pp
  let F : Nat → R := fun p => mul (mul (mu.getD p zero) ((tt p).getD 0 zero))
    (add (mul ((List.range d).foldl (fun a i => mul a ((tt p).getD (1 + nc + i) zero)) one) m)
      (mul c0 (((((tt p).drop 1).take nc).zip gamma).foldl (fun a xg => add a (mul xg.2 xg.1)) zero)))
  let G : Nat → R := fun p => sumTo (fun i => mul (mul (alpha.getD (p * d + i) zero)
    ((tt p).getD (1 + nc + d + i) zero)) ((tt p).getD (1 + nc + 2 * d + i) zero)) d
  unfold hostBracketRs hostBracketModel
  simp only []
  rw [foldl_pair _ F G ?hs np zero zero, zero_add, zero_add]
  case hs => exact fun a b p => Prod.ext rfl (foldl_range_add _ _ _)
  congr 1
  · refine sumTo_congr np (fun p _ => ?_)
    show mul (mul (mu.getD p zero) ((tt p).getD 0 zero)) (add (mul _ m) (mul c0 _)) = _
    have hcoords : ((tt p).drop 1).take nc = (v.drop (p * pp + 1)).take nc := by
      show ((((v.drop (p * pp)).take pp).drop 1).take nc) = _
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [getD_block v zero p pp 0 (by omega), Nat.add_zero, foldl_range_mul, one_mul, hcoords,
      foldl_zip_lin _ _ _ (by simp; omega),
      prodTo_congr d (fun i hi => getD_block v zero p pp (1 + nc + i) (by omega))]
  · congr 1
    refine sumTo_congr np (fun p _ => sumTo_congr d (fun i hi => ?_))
    show mul (mul _ ((tt p).getD (1 + nc + d + i) zero)) ((tt p).getD (1 + nc + 2 * d + i) zero) = _
    rw [getD_block v zero p pp _ (by omega), getD_block v zero p pp _ (by omega)]

/-- `link_claim`: `λ Σ_{k,p,i} α[k][p·d+i] π_i`, `π_i = mirror_pi(s[shift_i .. shift_i + w_i])`. -/
def linkClaimRs (nps : List Nat) (d : Nat) (widths shifts : Nat → Nat) (alpha : List (List R))
    (lam : R) (s : List R) : R :=
  let pis := fun i => mirrorPiRs ((s.drop (shifts i)).take (widths i))
  let acc := (List.range nps.length).foldl (fun acc k => (List.range (nps.getD k 0)).foldl
    (fun acc p => (List.range d).foldl (fun acc i =>
      add acc (mul ((alpha.getD k []).getD (p * d + i) zero) (pis i))) acc) acc) zero
  mul lam acc

variable (h2 : Char2 R)
include h2

/-- **`link_claim` is `λ Σ α π`.** -/
theorem linkClaimRs_eq (nps : List Nat) (d : Nat) (widths shifts : Nat → Nat)
    (alpha : List (List R)) (lam : R) (s : List R) :
    linkClaimRs nps d widths shifts alpha lam s
      = mul lam (sumTo (fun k => sumTo (fun p => sumTo (fun i =>
          mul ((alpha.getD k []).getD (p * d + i) zero) (piW ((s.drop (shifts i)).take (widths i))))
          d) (nps.getD k 0)) nps.length) := by
  unfold linkClaimRs
  simp only []
  congr 1
  have hi : ∀ (acc : R) k p, (List.range d).foldl (fun acc i => add acc
      (mul ((alpha.getD k []).getD (p * d + i) zero) (mirrorPiRs ((s.drop (shifts i)).take (widths i))))) acc
      = add acc (sumTo (fun i => mul ((alpha.getD k []).getD (p * d + i) zero)
          (piW ((s.drop (shifts i)).take (widths i)))) d) := fun acc k p => by
    rw [foldl_range_add]
    congr 1
    exact sumTo_congr d (fun i _ => by rw [mirrorPiRs_eq h2])
  simp only [hi]
  have hp : ∀ (acc : R) k, (List.range (nps.getD k 0)).foldl (fun acc p => add acc
      (sumTo (fun i => mul ((alpha.getD k []).getD (p * d + i) zero)
        (piW ((s.drop (shifts i)).take (widths i)))) d)) acc
      = add acc (sumTo (fun p => sumTo (fun i => mul ((alpha.getD k []).getD (p * d + i) zero)
          (piW ((s.drop (shifts i)).take (widths i)))) d) (nps.getD k 0)) :=
    fun acc k => foldl_range_add _ acc _
  simp only [hp]
  rw [foldl_range_add, zero_add]

end RustZk

/-! ## 2. The cube sum of the fused summand -/

section Fused

variable {R : Type} [LawfulIntegralDomain R]

/-- `Σ_s μ_s Σ_{u < N_s} W_s(u) f_s(u)`. -/
def dsum (P : Nat) (μ : Nat → R) (N : Nat → Nat) (W f : Nat → Nat → R) : R :=
  sumTo (fun s => mul (μ s) (sumTo (fun u => mul (W s u) (f s u)) (N s))) P

theorem dsum_add (P : Nat) (μ : Nat → R) (N : Nat → Nat) (W f g : Nat → Nat → R) :
    dsum P μ N W (fun s u => add (f s u) (g s u)) = add (dsum P μ N W f) (dsum P μ N W g) := by
  unfold dsum
  rw [← pl_sumTo_add]
  refine sumTo_congr P (fun s _ => ?_)
  rw [← left_distrib, ← pl_sumTo_add]
  congr 1
  exact sumTo_congr _ (fun u _ => left_distrib _ _ _)

theorem dsum_mul_left (P : Nat) (μ : Nat → R) (N : Nat → Nat) (W f : Nat → Nat → R) (c : R) :
    dsum P μ N W (fun s u => mul c (f s u)) = mul c (dsum P μ N W f) := by
  unfold dsum
  rw [← pl_sumTo_mul_left]
  refine sumTo_congr P (fun s _ => ?_)
  rw [mul_left_comm' c (μ s)]
  congr 1
  rw [← pl_sumTo_mul_left]
  exact sumTo_congr _ (fun u _ => mul_left_comm' (W s u) c (f s u))

theorem dsum_mul_right (P : Nat) (μ : Nat → R) (N : Nat → Nat) (W f : Nat → Nat → R) (c : R) :
    dsum P μ N W (fun s u => mul (f s u) c) = mul (dsum P μ N W f) c := by
  rw [mul_comm, ← dsum_mul_left]
  unfold dsum
  exact sumTo_congr P (fun s _ => by
    congr 1
    exact sumTo_congr _ (fun u _ => by
      show mul (W s u) (mul (f s u) c) = mul (W s u) (mul c (f s u))
      rw [mul_comm (f s u)]))

/-- The cube sum (data half) of the fused summand: lookup slots `s < P` with row points `pt s`,
mirror slots `q < Q` with row points `ptq q`; `prod s u j` the chunk product of slot `s` at lane
`u` and entry `j`, `es q u`, `e1s q u` the chunk of mirror slot `q` at `s` and at `1 + s`. -/
def fusedSum (w P Q : Nat) (pt ptq : Nat → List R) (μ : Nat → R) (en V : Nat → Nat → R)
    (prod : Nat → Nat → Nat → R) (M : Nat → R) (α : Nat → R) (es e1s : Nat → Nat → R) (lam : R) : R :=
  sumTo (fun j => add
    (dsum P μ (fun s => 2 ^ (pt s).length) (fun s u => mul (eqTab (pt s) u) (en s u))
      (fun s u => add (mul (prod s u j) (M j)) (mul (ind 0 j) (V s u))))
    (mul (mul (ind 0 j) lam)
      (sumTo (fun q => mul (α q) (sumTo (fun u => mul (eqTab (ptq q) u) (mul (es q u) (e1s q u)))
        (2 ^ (ptq q).length))) Q))) (2 ^ w)

/-- The batched mirror defect at `s` over mirror slots. -/
def mirrorO (Q : Nat) (ptq : Nat → List R) (α : Nat → R) (es e1s : Nat → Nat → R) (pis : Nat → R) : R :=
  sumTo (fun q => mul (α q) (sumTo (fun u => mul (eqTab (ptq q) u)
    (sub (mul (es q u) (e1s q u)) (pis q))) (2 ^ (ptq q).length))) Q

/-- **The fused cube sum minus the public claim** is `(Σ_j access(j) M(j) + rv) + λ O`. -/
theorem fused_sum_identity (w P Q : Nat) (pt ptq : Nat → List R) (μ : Nat → R) (en V : Nat → Nat → R)
    (prod : Nat → Nat → Nat → R) (M : Nat → R) (α : Nat → R) (es e1s : Nat → Nat → R)
    (pis : Nat → R) (lam : R) :
    sub (fusedSum w P Q pt ptq μ en V prod M α es e1s lam)
        (mul lam (sumTo (fun q => mul (α q) (pis q)) Q))
      = add (add (sumTo (fun j => mul (dsum P μ (fun s => 2 ^ (pt s).length)
              (fun s u => mul (eqTab (pt s) u) (en s u)) (fun s u => prod s u j)) (M j)) (2 ^ w))
            (dsum P μ (fun s => 2 ^ (pt s).length) (fun s u => mul (eqTab (pt s) u) (en s u)) V))
          (mul lam (mirrorO Q ptq α es e1s pis)) := by
  have hD : ∀ j, dsum P μ (fun s => 2 ^ (pt s).length) (fun s u => mul (eqTab (pt s) u) (en s u))
      (fun s u => add (mul (prod s u j) (M j)) (mul (ind 0 j) (V s u)))
      = add (mul (dsum P μ (fun s => 2 ^ (pt s).length) (fun s u => mul (eqTab (pt s) u) (en s u))
          (fun s u => prod s u j)) (M j))
        (mul (ind 0 j) (dsum P μ (fun s => 2 ^ (pt s).length) (fun s u => mul (eqTab (pt s) u) (en s u)) V)) :=
    fun j => by
      rw [dsum_add, dsum_mul_right _ _ _ _ (fun s u => prod s u j), dsum_mul_left _ _ _ _ V]
  have h0 : (0 : Nat) < 2 ^ w := Nat.two_pow_pos w
  unfold fusedSum
  rw [sumTo_congr _ (fun j _ => by rw [hD j, mul_assoc (ind 0 j) lam]), pl_sumTo_add, pl_sumTo_add,
    sum_ind_mul (fun _ => dsum P μ (fun s => 2 ^ (pt s).length)
      (fun s u => mul (eqTab (pt s) u) (en s u)) V) 0 _ h0,
    sum_ind_mul (fun _ => mul lam (sumTo (fun q => mul (α q) (sumTo (fun u => mul (eqTab (ptq q) u)
      (mul (es q u) (e1s q u))) (2 ^ (ptq q).length))) Q)) 0 _ h0]
  have hO : mirrorO Q ptq α es e1s pis
      = sub (sumTo (fun q => mul (α q) (sumTo (fun u => mul (eqTab (ptq q) u)
          (mul (es q u) (e1s q u))) (2 ^ (ptq q).length))) Q) (sumTo (fun q => mul (α q) (pis q)) Q) := by
    unfold mirrorO
    rw [← pl_sumTo_sub]
    refine sumTo_congr Q (fun q _ => ?_)
    rw [← mul_sub, sumTo_congr _ (fun u _ => mul_sub _ _ _), pl_sumTo_sub, pl_sumTo_mul_right,
      sumTo_eqTab_one, one_mul]
  rw [hO, mul_sub, sub_eq_add_neg, sub_eq_add_neg, add_assoc]

end Fused

/-! ## 3. The combined defect rejects -/

section Rejects

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The batched mirror defect over mirror slots `q < Q` (host `hostq q`), as a combination in `α`. -/
def mirrorSlots (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (ms : List Nat)
    (hostq : Nat → Nat) (Q : Nat) (s τ α : List R) : R :=
  linComb zero ((List.range Q).map (fun q =>
    mle (fun u => slotDefect chunk width shift q u s) (hostPt ms (hostq q) τ))) α

omit [DecidableEq R] in
/-- `mirrorO` with the chunk values at `s`, `1 + s` and `π` of the slices is `mirrorSlots`. -/
theorem mirrorO_eq_slots (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (ms : List Nat)
    (hostq : Nat → Nat) (Q : Nat) (s τ α : List R) (hα : α.length = Q) :
    mirrorO Q (fun q => hostPt ms (hostq q) τ) (fun q => α.getD q zero)
        (fun q u => mle (chunk q u) ((s.drop (shift q)).take (width q)))
        (fun q u => mle (chunk q u) (mirrorPt ((s.drop (shift q)).take (width q))))
        (fun q => piW ((s.drop (shift q)).take (width q)))
      = mirrorSlots chunk width shift ms hostq Q s τ α := by
  unfold mirrorO mirrorSlots
  rw [linComb_range _ Q α hα]
  refine sumTo_congr Q (fun q _ => ?_)
  congr 1
  rw [← sum_eq_mul_eq_mle]
  rfl

/-- At most one `λ` makes `L + λ O` vanish when `O ≠ 0`. -/
theorem lam_stage (S : List R) (hS : S.Nodup) (L O : R) (hO : O ≠ zero) :
    ((tuples S 1).filter (fun l => decide (add L (mul (l.headD zero) O) = zero))).length * S.length
      ≤ 1 * S.length ^ 1 := by
  have hdeg : ∀ pref suf : List R,
      PolyDeg (fun r => add L (mul ((pref ++ r :: suf).headD zero) O)) ((fun _ => 1) pref.length) := by
    intro pref suf
    cases pref with
    | nil => exact polyDeg_affine L O
    | cons a _ => exact polyDeg_const (add L (mul a O)) 1
  have hwit : ∃ c ∈ tuples [zero, one] 1, add L (mul (c.headD zero) O) ≠ zero := by
    by_cases hL : L = zero
    · refine ⟨[one], by simp [tuples], ?_⟩
      show add L (mul one O) ≠ zero
      rw [hL, zero_add, one_mul]; exact hO
    · refine ⟨[zero], by simp [tuples], ?_⟩
      show add L (mul zero O) ≠ zero
      rw [LawfulCommRing.zero_mul, add_zero]; exact hL
  have h := grid_zero_count S [zero, one] hS (fun l => add L (mul (l.headD zero) O)) 1 (fun _ => 1)
    hdeg hwit
  simpa [degSum] using h

variable (h2 : Char2 R)
include h2

/-- **A chunk that is not one-hot is caught.** Whatever the lookup part `L` (any function of the
row points, the other coins fixed), the combined defect `L + λ O` vanishes on at most
`(2 w_{q₀} + m_k + Q + 1) · |S|^(n-1)` of the coins `(s, τ_1 … τ_K, α, λ) ∈ S^n`. -/
theorem zk_mirror_rejects (S : List R) (hS : S.Nodup) (chunk : Nat → Nat → Nat → R)
    (width shift : Nat → Nat) (ms : List Nat) (hostq : Nat → Nat) (Q w q₀ u₀ : Nat)
    (hq : q₀ < Q) (hk : hostq q₀ < ms.length) (hu : u₀ < 2 ^ ms.getD (hostq q₀) 0)
    (hslice : shift q₀ + width q₀ ≤ w) (hbad : ¬ OneHot (chunk q₀ u₀) (width q₀)) (Lf : List R → R) :
    ((tuples S (w + (ms.sum + (Q + 1)))).filter (fun z => decide
        (add (Lf ((z.drop w).take ms.sum))
          (mul ((((z.drop w).drop ms.sum).drop Q).headD zero)
            (mirrorSlots chunk width shift ms hostq Q (z.take w) ((z.drop w).take ms.sum)
              (((z.drop w).drop ms.sum).take Q))) = zero))).length * S.length
      ≤ (2 * width q₀ + (ms.getD (hostq q₀) 0 + (Q + 1))) * S.length ^ (w + (ms.sum + (Q + 1))) := by
  have hA : ((tuples S w).filter (fun s => decide (slotDefect chunk width shift q₀ u₀ s = zero))).length
      * S.length ≤ 2 * width q₀ * S.length ^ w := by
    obtain ⟨c, hc⟩ : ∃ c, w = shift q₀ + (width q₀ + c) := ⟨w - shift q₀ - width q₀, by omega⟩
    rw [hc]
    exact count_slice S (shift q₀) (width q₀) c (2 * width q₀)
      (fun x => decide (mirrorDefect (chunk q₀ u₀) x = zero))
      (mirror_rejects h2 S hS (chunk q₀ u₀) (width q₀) hbad)
  refine count_compose S w (ms.sum + (Q + 1)) _ _ _ _ hA (fun s hs hAs => ?_)
  have hls := tuples_length S w s hs
  have hne : slotDefect chunk width shift q₀ u₀ s ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hAs; exact absurd hAs (by decide)
  have hc1 : (tuples S (ms.sum + (Q + 1))).filter (fun t => decide
        (add (Lf (((s ++ t).drop w).take ms.sum))
          (mul (((((s ++ t).drop w).drop ms.sum).drop Q).headD zero)
            (mirrorSlots chunk width shift ms hostq Q ((s ++ t).take w) (((s ++ t).drop w).take ms.sum)
              ((((s ++ t).drop w).drop ms.sum).take Q))) = zero))
      = (tuples S (ms.sum + (Q + 1))).filter (fun t => decide
        (add (Lf (t.take ms.sum)) (mul (((t.drop ms.sum).drop Q).headD zero)
          (mirrorSlots chunk width shift ms hostq Q s (t.take ms.sum) ((t.drop ms.sum).take Q))) = zero)) := by
    apply List.filter_congr
    intro t _
    rw [← hls, List.take_left, List.drop_left]
  rw [hc1]
  let tab : Nat → R := fun u => slotDefect chunk width shift q₀ u s
  have hA2 : ((tuples S ms.sum).filter (fun τ => decide (mle tab (hostPt ms (hostq q₀) τ) = zero))).length
      * S.length ≤ ms.getD (hostq q₀) 0 * S.length ^ ms.sum := by
    obtain ⟨c, hc⟩ := offset_split ms (hostq q₀) hk
    rw [hc]
    exact count_slice S _ _ c _ (fun x => decide (mle tab x = zero))
      (mle_zero_count S hS tab _ ⟨u₀, hu, hne⟩)
  refine count_compose S ms.sum (Q + 1) _ _ _ _ hA2 (fun τ hτ hAτ => ?_)
  have hlτ := tuples_length S _ τ hτ
  have hne2 : mle tab (hostPt ms (hostq q₀) τ) ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hAτ; exact absurd hAτ (by decide)
  have hc2 : (tuples S (Q + 1)).filter (fun t => decide
        (add (Lf ((τ ++ t).take ms.sum)) (mul ((((τ ++ t).drop ms.sum).drop Q).headD zero)
          (mirrorSlots chunk width shift ms hostq Q s ((τ ++ t).take ms.sum)
            (((τ ++ t).drop ms.sum).take Q))) = zero))
      = (tuples S (Q + 1)).filter (fun t => decide
        (add (Lf τ) (mul ((t.drop Q).headD zero)
          (mirrorSlots chunk width shift ms hostq Q s τ (t.take Q))) = zero)) := by
    apply List.filter_congr
    intro t _
    rw [← hlτ, List.take_left, List.drop_left]
  rw [hc2]
  have hlen : ((List.range Q).map (fun q =>
      mle (fun u => slotDefect chunk width shift q u s) (hostPt ms (hostq q) τ))).length = Q := by simp
  have hA3 := lin_zero_count S hS ((List.range Q).map (fun q =>
      mle (fun u => slotDefect chunk width shift q u s) (hostPt ms (hostq q) τ)))
    ⟨_, List.mem_map.mpr ⟨q₀, List.mem_range.mpr hq, rfl⟩, hne2⟩
  rw [hlen] at hA3
  refine count_compose S Q 1 Q 1 _ _ hA3 (fun α hα hAα => ?_)
  have hlα := tuples_length S _ α hα
  have hne3 : mirrorSlots chunk width shift ms hostq Q s τ α ≠ zero := fun h0 => by
    unfold mirrorSlots at h0
    rw [decide_eq_true h0] at hAα; exact absurd hAα (by decide)
  have hc3 : (tuples S 1).filter (fun t => decide (add (Lf τ) (mul (((α ++ t).drop Q).headD zero)
        (mirrorSlots chunk width shift ms hostq Q s τ ((α ++ t).take Q))) = zero))
      = (tuples S 1).filter (fun l => decide (add (Lf τ)
        (mul (l.headD zero) (mirrorSlots chunk width shift ms hostq Q s τ α)) = zero)) := by
    apply List.filter_congr
    intro t _
    rw [← hlα, List.take_left, List.drop_left]
  rw [hc3]
  exact lam_stage S hS _ _ hne3

omit [DecidableEq R] h2 in
/-- One-hot chunks have no mirror defect, at every coin. -/
theorem mirrorSlots_onehot (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (ms : List Nat)
    (hostq : Nat → Nat) (Q : Nat) (s τ α : List R)
    (hslice : ∀ q, q < Q → shift q + width q ≤ s.length)
    (hone : ∀ q u, q < Q → u < 2 ^ ms.getD (hostq q) 0 → OneHot (chunk q u) (width q)) :
    mirrorSlots chunk width shift ms hostq Q s τ α = zero := by
  unfold mirrorSlots
  have hz : (List.range Q).map (fun q =>
      mle (fun u => slotDefect chunk width shift q u s) (hostPt ms (hostq q) τ))
      = (List.range Q).map (fun _ => zero) := by
    apply List.map_congr_left
    intro q hq
    have hq' := List.mem_range.mp hq
    rw [mle_congr (w := fun _ => zero) _ (fun u hu => ?_), mle_const]
    have hlen : (hostPt ms (hostq q) τ).length ≤ ms.getD (hostq q) 0 := by
      unfold hostPt; simp only [List.length_take]; exact Nat.min_le_left _ _
    have hu' : u < 2 ^ ms.getD (hostq q) 0 :=
      Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hlen)
    unfold slotDefect
    apply mirrorDefect_onehot
    have hl : ((s.drop (shift q)).take (width q)).length = width q := by
      simp only [List.length_take, List.length_drop]; have := hslice q hq'; omega
    rw [hl]
    exact hone q u hq' hu'
  rw [hz]
  clear hz
  generalize α = α
  induction (List.range Q) generalizing α with
  | nil => cases α <;> rfl
  | cons _ l ih =>
    cases α with
    | nil => rfl
    | cons g gs =>
      show linComb (add zero (mul g zero)) _ gs = zero
      rw [LawfulCommRing.mul_zero, add_zero]
      exact ih gs

omit h2 in
/-- **With one-hot pointers a misread port is caught.** The mirror part vanishes at every coin,
so the combined defect is the lookup defect, which vanishes on at most
`(6 + C + m_k + P) · |S|^(n-1)` of `(τ_b, γ, τ_1 … τ_K, μ)`, for every `s`, `α`, `λ`. -/
theorem zk_lookup_rejects (S : List R) (hS : S.Nodup) (ms : List Nat) (host : Nat → Nat)
    (P C : Nat) (en : Nat → Nat → R) (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat)
    (entry : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P) (hk : host s₀ < ms.length)
    (hu : u₀ < 2 ^ ms.getD (host s₀) 0) (hen : en s₀ u₀ ≠ zero)
    (hlp : (port s₀ u₀).length = C) (hle : (entry (σ s₀ u₀)).length = C)
    (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ entry (σ s₀ u₀), x < 2 ^ 64)
    (hbad : entry (σ s₀ u₀) ≠ port s₀ u₀)
    (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (hostq : Nat → Nat) (Q : Nat)
    (s α : List R) (lam : R) (hslice : ∀ q, q < Q → shift q + width q ≤ s.length)
    (hone : ∀ q u, q < Q → u < 2 ^ ms.getD (hostq q) 0 → OneHot (chunk q u) (width q)) :
    ((tuples S ((6 + C) + (ms.sum + P))).filter (fun z => decide
        (add (lookupDefect ms host P en σ port entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
            ((z.drop (6 + C)).take ms.sum) ((z.drop (6 + C)).drop ms.sum))
          (mul lam (mirrorSlots chunk width shift ms hostq Q s ((z.drop (6 + C)).take ms.sum) α))
          = zero))).length * S.length
      ≤ ((6 + C) + (ms.getD (host s₀) 0 + P)) * S.length ^ ((6 + C) + (ms.sum + P)) := by
  have h := lookup_link_rejects S hS ms host P C en σ port entry s₀ u₀ hs hk hu hen hlp hle hwp hwe hbad
  have hc : (tuples S ((6 + C) + (ms.sum + P))).filter (fun z => decide
        (add (lookupDefect ms host P en σ port entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
            ((z.drop (6 + C)).take ms.sum) ((z.drop (6 + C)).drop ms.sum))
          (mul lam (mirrorSlots chunk width shift ms hostq Q s ((z.drop (6 + C)).take ms.sum) α))
          = zero))
      = (tuples S ((6 + C) + (ms.sum + P))).filter (fun z => decide
        (lookupDefect ms host P en σ port entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
            ((z.drop (6 + C)).take ms.sum) ((z.drop (6 + C)).drop ms.sum) = zero)) := by
    apply List.filter_congr
    intro z _
    rw [mirrorSlots_onehot chunk width shift ms hostq Q s _ α hslice hone,
      LawfulCommRing.mul_zero, add_zero]
  rw [hc]
  exact h

omit [DecidableEq R] in
/-- **The lookup part of the fused sum is the lookup defect** (one-hot pointers: the chunk
product at the cube point `j` is `[σ = j]`; characteristic 2: `+ rv` is `- rv`). -/
theorem fused_lookup_part (w P : Nat) (ms : List Nat) (host : Nat → Nat) (en : Nat → Nat → R)
    (σ : Nat → Nat → Nat) (port : Nat → Nat → List Nat) (entry : Nat → List Nat) (τb γ τ μ : List R)
    (hσ : ∀ s u, s < P → u < 2 ^ (hostPt ms (host s) τ).length → σ s u < 2 ^ w) :
    add (sumTo (fun j => mul (dsum P (fun s => μ.getD s zero) (fun s => 2 ^ (hostPt ms (host s) τ).length)
            (fun s u => mul (eqTab (hostPt ms (host s) τ) u) (en s u)) (fun s u => ind (σ s u) j))
          (coord τb γ (entry j))) (2 ^ w))
        (dsum P (fun s => μ.getD s zero) (fun s => 2 ^ (hostPt ms (host s) τ).length)
          (fun s u => mul (eqTab (hostPt ms (host s) τ) u) (en s u)) (fun s u => coord τb γ (port s u)))
      = lookupDefect ms host P en σ port entry τb γ τ μ := by
  rw [← sub_char2 h2]
  exact index_sum_sub_rv P w (fun s => hostPt ms (host s) τ) en σ (fun j => coord τb γ (entry j))
    (fun s u => coord τb γ (port s u)) (fun s => μ.getD s zero) hσ

end Rejects

/-! ## 4. Falsifiers over `GF(2)`

The weight-three chunk `{1, 2, 3}` has mirror defect `1` at `s = (1, 0)`. If its lookup sums
balance (`L = 0`, the attack of the transparent test
`a_weight_three_pointer_that_passes_the_lookup_fails_the_mirror`), the combined defect is `λ · 1`:
zero, so accepted, at `λ = 0` (a check without the mirror term), and nonzero at `λ = 1`. -/

section Falsifiers

attribute [local instance] boolRing

theorem falsifier_no_lambda_accepts_weight_three :
    add (zero : Bool) (mul false (mirrorDefect weightThree [true, false])) = zero := by decide

theorem falsifier_lambda_rejects_weight_three :
    add (zero : Bool) (mul true (mirrorDefect weightThree [true, false])) ≠ zero := by decide

end Falsifiers

end Dsig.Piop.PointerLink
