/-
# `Dsig.Piop.PointerLinkRows` — ports as rows

`crates/dsig-slab/src/pointer_link.rs` runs the row side of a host of `2^m` lanes and `P` ports as
one sum-check over the `pv + m` variables of its *rows*, `pv = ⌈log2 P⌉`: row `p + 2^pv · u` is
port `p` of lane `u` (the order of the pointer segment, one word per lane and port), and a row of
no port (`P ≤ p < 2^pv`) is a disabled port with no pointer. The sum-check ends at `(π, ρ)` and the prover sends
one value per column of the rows (`en`, the coordinates, the chunk forms) where it sent one per
port and column.

The pointer segment is indexed by rows already, so its values are point claims. The host is not:
a row's `en` and coordinates are words of lane `u` that the public port list names.
`mle_portRows` is the *gather*: the extension of a row column at `(π, ρ)` is

  `Σ_{p < P} eq(π, p) · f_p~(ρ)`,

a linear claim on the host with the public weights `eq(π, p)`, one term per port (a
`Dsig.Spine.ClaimBatch.LinClaim`; the batch is `claim_batch_sound`). `mle_gather` is the weight the
verifier computes for it (`Gather::eval`: one entry of the `eq` table of the batch point per
term).

What the rows change in the soundness argument, for `K` hosts:

* `rows_lookup_rejects`: an enabled port that misreads makes the lookup defect over the rows
  vanish on at most `(6 + C + pv_k + m_k + K) / |S|` of the coins `(τ_b, γ, τ_1 … τ_K, μ)`. It is
  `lookup_link_rejects` with one slot per host: `μ` has one weight per host where it had one per
  port, and the `P` of that bound is `pv_k + K` here.
* `rows_onehot_rejects`: a chunk of a port that is not one-hot makes the batched mirror defect
  vanish on at most `(2 w_i + pv + m + d) / |S|` of `(r, τ_k, α)`: `batched_defect_rejects` with
  `d` slots where `batched_onehot_rejects` had `P · d`. A row of no port holds no pointer (the
  zero word, which a tiled layout does not commit), so its chunks are checked against zero and
  the target's `π` term carries the weight of the rows that are ports, `live_weight`
  (`rowMirror`; `PointerLinkRust.row_identity`). `rows_mirror_complete`: one-hot ports and zero
  rows of no port give a zero defect at every point.
* `rows_lookup_complete`: if every enabled port holds the entry its pointer selects, the defect
  is zero at every coin.

Teeth. `rowsDefect_ignores_padding`: the lookup defect does not read a row of no port, whatever
the lane holds there, so `p₀ < P` in `rows_lookup_rejects` carries weight.
`padding_row_needs_the_live_weight`: checked against `π` as a port is, the zero chunk of a row of
no port fails. `rows_instance_rejects` / `rows_instance_complete`: a host of three ports and two
lanes over `GF(2)`, where a misread at port 2 of lane 1 gives a nonzero defect at a coin and the
honest table gives zero at that coin.
-/
import Dsig.Piop.PointerLinkBinExt
import Dsig.Tactics.StdAxioms

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing

/-! ## 1. The gather -/

section Gather

variable {R : Type} [LawfulIntegralDomain R]

/-- The rows of a host of `P` ports and `2^pv` port slots: row `p + 2^pv · u` holds `f p u`, the
value of port `p` in lane `u`; a row of no port is zero. -/
def portRows (pv P : Nat) (f : Nat → Nat → R) (x : Nat) : R :=
  if x % 2 ^ pv < P then f (x % 2 ^ pv) (x / 2 ^ pv) else zero

/-- A row of no port is zero, whatever the lane holds. -/
theorem portRows_padding (pv P : Nat) (f : Nat → Nat → R) (x : Nat) (h : P ≤ x % 2 ^ pv) :
    portRows pv P f x = zero := by
  unfold portRows
  rw [ite_eq_right (by omega)]

/-- Row `p + 2^pv · u` is port `p` of lane `u`. -/
theorem portRows_at (pv P : Nat) (f : Nat → Nat → R) (p u : Nat) (hp : p < P) (hP : P ≤ 2 ^ pv) :
    portRows pv P f (p + 2 ^ pv * u) = f p u := by
  have hp' : p < 2 ^ pv := Nat.lt_of_lt_of_le hp hP
  unfold portRows
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp', Nat.add_mul_div_left _ _ (Nat.two_pow_pos pv),
    Nat.div_eq_of_lt hp', Nat.zero_add, ite_eq_left hp]

theorem sumTo_trunc (g : Nat → R) (P : Nat) : ∀ c,
    sumTo (fun x => if x < P then g x else zero) (P + c) = sumTo g P
  | 0 => sumTo_congr P (fun _ hx => ite_eq_left hx)
  | c + 1 => by
    show add (sumTo (fun x => if x < P then g x else zero) (P + c))
      (if P + c < P then g (P + c) else zero) = sumTo g P
    rw [sumTo_trunc g P c, ite_eq_right (by omega), add_zero]

/-- **The gather.** The extension of a row column at `(π, ρ)` is the combination of the ports'
columns at `ρ` with the weights `eq(π, p)`. -/
theorem mle_portRows (P : Nat) (f : Nat → Nat → R) (π ρ : List R) (hP : P ≤ 2 ^ π.length) :
    mle (portRows π.length P f) (π ++ ρ) = sumTo (fun p => mul (eqTab π p) (mle (f p) ρ)) P := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => portRows π.length P f (lo + 2 ^ π.length * hi)) π
      = sumTo (fun p => mul (eqTab π p) (f p hi)) P := fun hi => by
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ π.length = P + c := ⟨2 ^ π.length - P, by omega⟩
    have ht := sumTo_trunc (fun p => mul (eqTab π p) (f p hi)) P c
    rw [← hc] at ht
    rw [← sum_eq_mul_eq_mle, ← ht]
    refine sumTo_congr _ (fun lo hlo => ?_)
    show mul (eqTab π lo) (portRows π.length P f (lo + 2 ^ π.length * hi))
      = if lo < P then mul (eqTab π lo) (f lo hi) else zero
    unfold portRows
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos π.length), Nat.div_eq_of_lt hlo, Nat.zero_add]
    by_cases h : lo < P
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, LawfulCommRing.mul_zero]
  rw [show (fun hi => mle (fun lo => portRows π.length P f (lo + 2 ^ π.length * hi)) π)
    = fun hi => sumTo (fun p => mul (eqTab π p) (f p hi)) P from funext hin, mle_sumTo]
  exact sumTo_congr P (fun p _ => mle_scale _ _ _)

/-- The extension of the indicator of `a` is the entry `a` of the `eq` table. -/
theorem mle_ind_eqTab (y : List R) (a : Nat) (ha : a < 2 ^ y.length) :
    mle (ind a) y = eqTab y a := by
  rw [← sum_eq_mul_eq_mle, sumTo_congr _ (fun x _ => mul_comm (eqTab y x) (ind a x))]
  exact sum_ind_mul (eqTab y) a _ ha

/-- **The weight of a gather.** A claim `Σ_x L(x) m(x) = v` with `L(x) = Σ_t c_t [x = a_t]` has the
weight `L~(y) = Σ_t c_t eq_table(y)[a_t]` at the batch's point: what `Gather::eval` computes for the
variables its terms index. -/
theorem mle_gather (T : Nat) (c : Nat → R) (a : Nat → Nat) (y : List R)
    (ha : ∀ t, t < T → a t < 2 ^ y.length) :
    mle (fun x => sumTo (fun t => mul (c t) (ind (a t) x)) T) y
      = sumTo (fun t => mul (c t) (eqTab y (a t))) T := by
  rw [mle_sumTo]
  refine sumTo_congr T (fun t ht => ?_)
  rw [mle_scale]
  congr 1
  exact mle_ind_eqTab y (a t) (ha t ht)

end Gather

/-! ## 2. The lookup over rows -/

section Rows

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The row variables of `K` hosts: host `k` has `pv k` port variables and `m k` lane variables. -/
def rowVars (K : Nat) (pv m : Nat → Nat) : List Nat := (List.range K).map (fun k => pv k + m k)

theorem rowVars_getD (K : Nat) (pv m : Nat → Nat) (k : Nat) (hk : k < K) :
    (rowVars K pv m).getD k 0 = pv k + m k := by
  simp [rowVars, List.getD_eq_getElem?_getD, hk]

/-- The lookup defect over rows at the coins `(τ_b, γ, τ, μ)`: one slot per host. Row `x` of host
`k` is port `x mod 2^pv_k` of lane `x / 2^pv_k`, enabled by `en k p u` when `p < P k`, reading the
tuple `port k p u` against the entry `entry (σ k p u)` its pointer selects. -/
def rowsDefect (K : Nat) (pv m P : Nat → Nat) (en : Nat → Nat → Nat → R)
    (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat) (entry : Nat → List Nat)
    (τb γ τ μ : List R) : R :=
  lookupDefect (rowVars K pv m) (fun k => k) K
    (fun k x => portRows (pv k) (P k) (en k) x)
    (fun k x => σ k (x % 2 ^ pv k) (x / 2 ^ pv k))
    (fun k x => port k (x % 2 ^ pv k) (x / 2 ^ pv k)) entry τb γ τ μ

/-- The lookup over rows rejects, for any way of making `τ_b` and `γ` of `q` coins that hides the
misread port's defect on at most `B · |S|^(q-1)` of them (`lookup_link_rejects_of`). -/
theorem rows_lookup_rejects_of (q B : Nat) (tb gm : List R → List R) (S : List R) (hS : S.Nodup) (K : Nat) (pv m P : Nat → Nat)
    (en : Nat → Nat → Nat → R) (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat)
    (entry : Nat → List Nat) (k₀ p₀ u₀ : Nat) (hk : k₀ < K) (hp : p₀ < P k₀)
    (hP : P k₀ ≤ 2 ^ pv k₀) (hu : u₀ < 2 ^ m k₀) (hen : en k₀ p₀ u₀ ≠ zero)
    (hA : ((tuples S q).filter (fun cz => decide
        (portDefect (tb cz) (gm cz) (entry (σ k₀ p₀ u₀)) (port k₀ p₀ u₀) = zero))).length * S.length ≤ B * S.length ^ q) :
    ((tuples S (q + ((rowVars K pv m).sum + K))).filter (fun z => decide
        (rowsDefect K pv m P en σ port entry (tb (z.take q)) (gm (z.take q))
          ((z.drop q).take (rowVars K pv m).sum) ((z.drop q).drop (rowVars K pv m).sum)
          = zero))).length * S.length
      ≤ (B + (pv k₀ + m k₀ + K)) * S.length ^ (q + ((rowVars K pv m).sum + K)) := by
  have hp' : p₀ < 2 ^ pv k₀ := Nat.lt_of_lt_of_le hp hP
  have hx : p₀ + 2 ^ pv k₀ * u₀ < 2 ^ (pv k₀ + m k₀) := by
    rw [Nat.pow_add]
    calc p₀ + 2 ^ pv k₀ * u₀ < 2 ^ pv k₀ + 2 ^ pv k₀ * u₀ := by omega
      _ = 2 ^ pv k₀ * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ pv k₀ * 2 ^ m k₀ := Nat.mul_le_mul_left _ hu
  have hmod : (p₀ + 2 ^ pv k₀ * u₀) % 2 ^ pv k₀ = p₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']
  have hdiv : (p₀ + 2 ^ pv k₀ * u₀) / 2 ^ pv k₀ = u₀ := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (pv k₀)), Nat.div_eq_of_lt hp', Nat.zero_add]
  have h := lookup_link_rejects_of q B tb gm S hS (rowVars K pv m) (fun k => k) K
    (fun k x => portRows (pv k) (P k) (en k) x)
    (fun k x => σ k (x % 2 ^ pv k) (x / 2 ^ pv k))
    (fun k x => port k (x % 2 ^ pv k) (x / 2 ^ pv k)) entry k₀ (p₀ + 2 ^ pv k₀ * u₀) hk
    (by simp [rowVars, hk])
    (by rw [rowVars_getD K pv m k₀ hk]; exact hx)
    (by rw [portRows_at _ _ _ _ _ hp hP]; exact hen)
    (by rw [hmod, hdiv]; exact hA)
  rw [rowVars_getD K pv m k₀ hk] at h
  exact h

/-- **The lookup over rows rejects.** If an enabled port `p₀ < P_k` of lane `u₀` of host `k₀`
reads a tuple of `C` words different from the entry its pointer selects, the defect vanishes on at
most `(6 + C + pv_k + m_k + K) · |S|^(n-1)` of the coins `(τ_b, γ, τ_1 … τ_K, μ) ∈ S^n`,
`n = 6 + C + Σ_k (pv_k + m_k) + K`. -/
theorem rows_lookup_rejects (S : List R) (hS : S.Nodup) (K : Nat) (pv m P : Nat → Nat) (C : Nat)
    (en : Nat → Nat → Nat → R) (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat)
    (entry : Nat → List Nat) (k₀ p₀ u₀ : Nat) (hk : k₀ < K) (hp : p₀ < P k₀)
    (hP : P k₀ ≤ 2 ^ pv k₀) (hu : u₀ < 2 ^ m k₀) (hen : en k₀ p₀ u₀ ≠ zero)
    (hlp : (port k₀ p₀ u₀).length = C) (hle : (entry (σ k₀ p₀ u₀)).length = C)
    (hwp : ∀ x ∈ port k₀ p₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ entry (σ k₀ p₀ u₀), x < 2 ^ 64)
    (hbad : entry (σ k₀ p₀ u₀) ≠ port k₀ p₀ u₀) :
    ((tuples S ((6 + C) + ((rowVars K pv m).sum + K))).filter (fun z => decide
        (rowsDefect K pv m P en σ port entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take (rowVars K pv m).sum) ((z.drop (6 + C)).drop (rowVars K pv m).sum)
          = zero))).length * S.length
      ≤ ((6 + C) + (pv k₀ + m k₀ + K)) * S.length ^ ((6 + C) + ((rowVars K pv m).sum + K)) := by
  refine rows_lookup_rejects_of (6 + C) (6 + C) (·.take 6) (·.drop 6) S hS K pv m P en σ port entry k₀ p₀ u₀ hk hp hP hu hen ?_
  have := port_defect_rejects S hS _ _ (hle.trans hlp.symm) hwe hwp hbad
  rwa [hlp] at this

/-- **Completeness.** If every enabled port holds the entry its pointer selects, the defect over
rows is zero at every coin. -/
theorem rows_lookup_complete (K : Nat) (pv m P : Nat → Nat) (en : Nat → Nat → Nat → R)
    (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat) (entry : Nat → List Nat)
    (hok : ∀ k p u, k < K → p < P k → en k p u ≠ zero → entry (σ k p u) = port k p u)
    (τb γ τ μ : List R) :
    rowsDefect K pv m P en σ port entry τb γ τ μ = zero := by
  unfold rowsDefect lookupDefect
  apply sumTo_eq_zero
  intro k hk
  have hz : ∀ x, mul (portRows (pv k) (P k) (en k) x)
      (portDefect τb γ (entry (σ k (x % 2 ^ pv k) (x / 2 ^ pv k)))
        (port k (x % 2 ^ pv k) (x / 2 ^ pv k))) = zero := fun x => by
    unfold portRows
    by_cases hx : x % 2 ^ pv k < P k
    · rw [ite_eq_left hx]
      by_cases he : en k (x % 2 ^ pv k) (x / 2 ^ pv k) = zero
      · rw [he, LawfulCommRing.zero_mul]
      · rw [hok k _ _ hk hx he]
        unfold portDefect
        rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
    · rw [ite_eq_right hx, LawfulCommRing.zero_mul]
  show mul (μ.getD k zero) (mle (fun x => mul (portRows (pv k) (P k) (en k) x)
    (portDefect τb γ (entry (σ k (x % 2 ^ pv k) (x / 2 ^ pv k)))
      (port k (x % 2 ^ pv k) (x / 2 ^ pv k)))) (hostPt (rowVars K pv m) k τ)) = zero
  rw [show (fun x => mul (portRows (pv k) (P k) (en k) x)
    (portDefect τb γ (entry (σ k (x % 2 ^ pv k) (x / 2 ^ pv k)))
      (port k (x % 2 ^ pv k) (x / 2 ^ pv k)))) = fun _ => (zero : R) from funext hz, mle_const,
    LawfulCommRing.mul_zero]

omit [DecidableEq R] in
/-- **A row of no port is not read.** Two tables that agree on the ports `p < P_k` have the same
defect: what a lane holds in a row of no port is never checked, so the hypothesis `p₀ < P k₀` of
`rows_lookup_rejects` cannot be dropped. -/
theorem rowsDefect_ignores_padding (K : Nat) (pv m P : Nat → Nat) (en en' : Nat → Nat → Nat → R)
    (σ : Nat → Nat → Nat → Nat) (port : Nat → Nat → Nat → List Nat) (entry : Nat → List Nat)
    (hen : ∀ k p u, p < P k → en k p u = en' k p u) (τb γ τ μ : List R) :
    rowsDefect K pv m P en σ port entry τb γ τ μ = rowsDefect K pv m P en' σ port entry τb γ τ μ := by
  have h : (fun k x => portRows (pv k) (P k) (en k) x)
      = (fun k x => portRows (pv k) (P k) (en' k) x) := by
    funext k x
    unfold portRows
    by_cases hx : x % 2 ^ pv k < P k
    · rw [ite_eq_left hx, ite_eq_left hx, hen k _ _ hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  unfold rowsDefect
  rw [h]

end Rows

/-! ## 3. One-hot pointers in the rows that are ports -/

section OneHotRows

variable {R : Type} [LawfulIntegralDomain R]

/-- `1` on a row that is a port, `0` on a row of no port. -/
def realRow (pv P : Nat) (x : Nat) : R := portRows pv P (fun _ _ => one) x

/-- The mirror defect of chunk `i` of row `x` of a host of `P` ports at the index point `r`: a
port's chunk against `π`, the chunk of a row of no port against zero (the `O` of
`row_identity`). -/
def rowMirror (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (pv P : Nat) (i x : Nat)
    (r : List R) : R :=
  sub (mul (mle (chunk i x) ((r.drop (shift i)).take (width i)))
      (mle (chunk i x) (mirrorPt ((r.drop (shift i)).take (width i)))))
    (mul (realRow pv P x) (piW ((r.drop (shift i)).take (width i))))

/-- On a port it is the mirror defect. -/
theorem rowMirror_port (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (pv P i x : Nat)
    (r : List R) (hx : x % 2 ^ pv < P) :
    rowMirror chunk width shift pv P i x r = slotDefect chunk width shift i x r := by
  unfold rowMirror realRow portRows slotDefect mirrorDefect
  rw [ite_eq_left hx, one_mul]

/-- On a row of no port the zero chunk has no defect. -/
theorem rowMirror_padding (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (pv P i x : Nat)
    (r : List R) (hx : P ≤ x % 2 ^ pv) (hz : ∀ j, chunk i x j = zero) :
    rowMirror chunk width shift pv P i x r = zero := by
  unfold rowMirror realRow
  rw [portRows_padding _ _ _ _ hx, LawfulCommRing.zero_mul,
    show chunk i x = fun _ => (zero : R) from funext hz, mle_const, LawfulCommRing.zero_mul,
    LawfulCommRing.sub_self]

/-- **The live weight.** `Σ_x eq(τ, x) [x is a port]` over the rows is `Σ_{p < P} eq(π, p)`, `π` the
port variables of the row point `τ = π ++ ρ`: the `live` of `row_identity`, as `row_target`
computes it. -/
theorem live_weight (P : Nat) (π ρ : List R) (hP : P ≤ 2 ^ π.length) :
    sumTo (fun x => mul (eqTab (π ++ ρ) x) (realRow π.length P x)) (2 ^ (π ++ ρ).length)
      = sumTo (fun p => eqTab π p) P := by
  rw [sum_eq_mul_eq_mle]
  show mle (portRows π.length P (fun _ _ => one)) (π ++ ρ) = _
  rw [mle_portRows P _ π ρ hP]
  exact sumTo_congr P (fun p _ => by rw [mle_const, mul_one])

theorem linComb_map_zero : ∀ (l : List Nat) (a : R) (gs : List R),
    linComb a (l.map (fun _ => (zero : R))) gs = a
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | _ :: l, a, g :: gs => by
    show linComb (add a (mul g zero)) (l.map (fun _ => (zero : R))) gs = a
    rw [LawfulCommRing.mul_zero, add_zero, linComb_map_zero l a gs]

/-- **Completeness.** If every chunk of a port is one-hot and every chunk of a row of no port is
zero, the batched mirror defect over rows is zero at every `(r, τ, α)`. -/
theorem rows_mirror_complete (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat)
    (pv P d : Nat) (r τ α : List R) (hr : ∀ i, i < d → shift i + width i ≤ r.length)
    (hport : ∀ i x, i < d → x % 2 ^ pv < P → OneHot (chunk i x) (width i))
    (hpad : ∀ i x j, i < d → P ≤ x % 2 ^ pv → chunk i x j = zero) :
    batchedDefect (rowMirror chunk width shift pv P) d r τ α = zero := by
  have hrow : ∀ i, i < d → mle (fun x => rowMirror chunk width shift pv P i x r) τ = zero :=
    fun i hi => by
    have hz : (fun x => rowMirror chunk width shift pv P i x r) = fun _ => (zero : R) := by
      funext x
      by_cases hx : x % 2 ^ pv < P
      · rw [rowMirror_port _ _ _ _ _ _ _ _ hx]
        have hl : ((r.drop (shift i)).take (width i)).length = width i := by
          have := hr i hi
          simp only [List.length_take, List.length_drop]; omega
        exact mirrorDefect_onehot _ _ (by rw [hl]; exact hport i x hi hx)
      · exact rowMirror_padding _ _ _ _ _ _ _ _ (by omega) (fun j => hpad i x j hi (by omega))
    rw [hz, mle_const]
  unfold batchedDefect
  rw [List.map_congr_left (g := fun _ => (zero : R))
    (fun i hi => hrow i (List.mem_range.mp hi)), linComb_map_zero]

variable [DecidableEq R]

/-- **The batched one-hot check over rows.** `chunk i x` is chunk `i` of the pointer of row `x`.
If chunk `i₀` of port `p₀ < P` of lane `u₀ < 2^m` is not one-hot, the batched mirror defect of the
host's `d` chunks vanishes on at most `(2 w_{i₀} + pv + m + d) · |S|^(n-1)` of the challenge
tuples `(r, τ, α) ∈ S^(w + pv + m + d)`, whatever the other rows hold. -/
theorem rows_onehot_rejects (h2 : Char2 R) (S : List R) (hS : S.Nodup) (chunk : Nat → Nat → Nat → R)
    (width shift : Nat → Nat) (w pv m d P i₀ p₀ u₀ : Nat) (hi : i₀ < d) (hp : p₀ < P)
    (hP : P ≤ 2 ^ pv) (hu : u₀ < 2 ^ m) (hslice : shift i₀ + width i₀ ≤ w)
    (hbad : ¬ OneHot (chunk i₀ (p₀ + 2 ^ pv * u₀)) (width i₀)) :
    ((tuples S (w + ((pv + m) + d))).filter (fun z => decide
        (batchedDefect (rowMirror chunk width shift pv P) d (z.take w) ((z.drop w).take (pv + m))
          ((z.drop w).drop (pv + m)) = zero))).length * S.length
      ≤ (2 * width i₀ + ((pv + m) + d)) * S.length ^ (w + ((pv + m) + d)) := by
  have hp' : p₀ < 2 ^ pv := Nat.lt_of_lt_of_le hp hP
  have hx : p₀ + 2 ^ pv * u₀ < 2 ^ (pv + m) := by
    rw [Nat.pow_add]
    calc p₀ + 2 ^ pv * u₀ < 2 ^ pv + 2 ^ pv * u₀ := by omega
      _ = 2 ^ pv * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ pv * 2 ^ m := Nat.mul_le_mul_left _ hu
  have hmod : (p₀ + 2 ^ pv * u₀) % 2 ^ pv < P := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']; exact hp
  have hfun : (fun r => decide (rowMirror chunk width shift pv P i₀ (p₀ + 2 ^ pv * u₀) r = zero))
      = (fun r => decide (slotDefect chunk width shift i₀ (p₀ + 2 ^ pv * u₀) r = zero)) := by
    funext r
    rw [rowMirror_port _ _ _ _ _ _ _ _ hmod]
  have hA := slotDefect_count h2 S hS chunk width shift w i₀ (p₀ + 2 ^ pv * u₀) hslice hbad
  rw [← hfun] at hA
  exact batched_defect_rejects S hS (rowMirror chunk width shift pv P) w (pv + m) d i₀
    (p₀ + 2 ^ pv * u₀) (2 * width i₀) hi hx hA

end OneHotRows

/-- **The `π` term is weighted by the live rows.** A row of no port holds the zero chunk. Against
`π`, as a port is checked, the zero chunk fails at the grid point `g`; as a row of no port its
defect is zero at every point. (Row 3 of a host of three ports, `pv = 2`.) -/
theorem padding_row_needs_the_live_weight :
    slotDefect (fun _ _ _ => (zero : BinExt320)) (fun _ => 1) (fun _ => 0) 0 3 [binNode 2] ≠ zero
      ∧ ∀ r : List BinExt320,
        rowMirror (fun _ _ _ => (zero : BinExt320)) (fun _ => 1) (fun _ => 0) 2 3 0 3 r = zero :=
  ⟨zero_chunk_violates_binExt,
    fun r => rowMirror_padding _ _ _ _ _ _ _ r (by decide) (fun _ => rfl)⟩

/-! ## 4. An instance over `GF(2)` -/

section Instance

/-- `GF(2)` is an integral domain. -/
abbrev boolDomain : LawfulIntegralDomain Bool :=
  { boolRing with zero_ne_one := by decide, mul_eq_zero := by decide }

attribute [local instance] boolDomain

/-- One host of two lanes and three ports (`pv = 2`, `m = 1`), one-word tuples. Port `p` of lane
`u` is enabled and points at entry `2 u + p`; the entries hold `j + 10`. -/
def instEntry (j : Nat) : List Nat := [j + 10]

/-- The honest ports. -/
def instPort (_k p u : Nat) : List Nat := [2 * u + p + 10]

/-- Port 2 of lane 1 reads `99` where its entry holds `14`. -/
def instPortBad (_k p u : Nat) : List Nat := if p = 2 ∧ u = 1 then [99] else [2 * u + p + 10]

/-- A coin: `τ_b = (1,1,0,0,0,0)` (bit 3 of a word), `γ = (1)`, the row point `(0, 1, 1)` (port 2
of lane 1), `μ = (1)`. -/
theorem rows_instance_rejects :
    rowsDefect 1 (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ _ _ => true)
      (fun _ p u => 2 * u + p) instPortBad instEntry
      [true, true, false, false, false, false] [true] [false, true, true] [true] ≠ (zero : Bool) := by
  decide

theorem rows_instance_complete :
    rowsDefect 1 (fun _ => 2) (fun _ => 1) (fun _ => 3) (fun _ _ _ => true)
      (fun _ p u => 2 * u + p) instPort instEntry
      [true, true, false, false, false, false] [true] [false, true, true] [true] = (zero : Bool) := by
  decide

end Instance

#assert_std_axioms Dsig.Piop.PointerLink.mle_portRows
#assert_std_axioms Dsig.Piop.PointerLink.mle_gather
#assert_std_axioms Dsig.Piop.PointerLink.rows_lookup_rejects
#assert_std_axioms Dsig.Piop.PointerLink.rows_lookup_complete
#assert_std_axioms Dsig.Piop.PointerLink.rowsDefect_ignores_padding
#assert_std_axioms Dsig.Piop.PointerLink.rows_onehot_rejects
#assert_std_axioms Dsig.Piop.PointerLink.rows_mirror_complete
#assert_std_axioms Dsig.Piop.PointerLink.live_weight
#assert_std_axioms Dsig.Piop.PointerLink.padding_row_needs_the_live_weight
#assert_std_axioms Dsig.Piop.PointerLink.rows_instance_rejects
#assert_std_axioms Dsig.Piop.PointerLink.rows_instance_complete

end Dsig.Piop.PointerLink
