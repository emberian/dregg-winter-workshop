import Dsig.Piop.PointerLinkSound
import Dsig.Piop.PointerLinkRows
import Dsig.Piop.TwistClosedForms
import Dsig.Piop.TwistSharedAlg
import Dsig.Spine.LinearBatch
import Dsig.Spine.Tiling
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.PortChecks` — the adjacent and aligned links of `dsig-slab`

`dsig-v2/crates/dsig-slab/src/adjacent_link.rs` (`AdjacentLinkCo`) and
`dsig-v2/crates/dsig-slab/src/aligned_link.rs` (`AlignedLinkCo`) link a port of lane `u` to a
record with nothing committed beside the table. Words are compressed as in
`Dsig.Piop.PointerLink` (`compress`, `coord`, `portDefect`); the Rust's `1 + a` and `P + N` are
`1 - a` and `N - P` in characteristic 2, and are written that way here.

## 1. Adjacent link: the shift defect

An enabled port of lane `u` claims the record of lane `u + 1`; the last lane's next record is the
zero tuple (`nextRec`). The shift defect is the lookup defect of `Dsig.Piop.PointerLink` with one
host and the pointer `u ↦ u + 1` (`shiftDefect`).

* `shift_link_rejects` (and `_next`, `_last`): an enabled port whose tuple differs from
  `nextRec (u + 1)` makes the defect vanish on at most `(6 + C + m + P) / |S|` of the coins
  `(τ_b, γ, τ, μ)`. A corollary of `lookup_link_rejects`.
* `shift_link_complete`: if every enabled port holds the next record, the defect is zero at every
  coin.
* Static links: `staticDefect` is the same defect with any pointer `σ` that is a fixed function
  of the port's row, into any entries (another region's records): `static_link_rejects`,
  `static_link_complete`; `row_link_rejects` (every lane reads row `r₀`: a broadcast) and
  `cross_shift_link_rejects` (lane `u` reads lane `u + s` of another region of `2^mB` lanes).
  The shift defect is `σ u = u + 1` into `nextRec`.
* `staticDefect_cube`: the defect is `Σ_u eq(τ, u) · summand(u)`, the summand being the Rust
  `shift_summand` (`shiftSummand`) of lane `u`'s values (`laneEn`, `lanePort`, `laneEntry`), so
  it is the hypercube sum the degree-3 shift sum-check proves zero.
* `static_check_sound`: the shift sum-check composed with the rejection. If an enabled port is
  wrong, the coins and challenges `(z, ρ)` on which the verifier accepts *and* the values the
  prover sends at `ρ` are the true ones number at most `((6 + C + m + P) + 3 m) / |S|` of all.
  As in `Dsig.Spine.ClaimBatch.claim_batch_sound` the true partial sums `Tsum` and round
  polynomials `G` are hypotheses, tied to the defect at the start (`hinit`) and to
  `eq(τ, ρ) · shiftSummand` of the true values at the end (`hfinal`).

## 2. The successor relation (the lane batch)

`succEval` is the Rust `successor_eval`:
`Σ_k Π_{i<k} x_i (1 - y_i) · (1 - x_k) y_k · Π_{i>k} eq(x_i, y_i)`, low bit first.

* `succEval_bits`: on Boolean points it is `[y = x + 1]` (no wrap).
* `succEval_bits_snd`: at any `ρ` and a Boolean `v`, it is `eq(ρ, v - 1)` (`0` at `v = 0`).
* `succ_sum`: `N~(ρ) = Σ_v S(ρ, v) f(v)` for `N(u) = f(u + 1)` below the last lane and `0` at
  it: the identity the lane batch uses for `N_c(ρ)`.
* `mle_succTab`: `succEval ρ y` is the multilinear extension in `y` of `v ↦ succEval ρ (bits v)`,
  so the verifier's `S~(ρ, ρ₂)` is the extension the lane batch's last round needs.

## 2b. One chain (`AdjacentHost::chain`)

A chain host's summand gains `μ' · a(u + 1) · (1 - e(u))`: `a(v)` whether lane `v` is active (`0`
past the last lane, `nextTab`), `e(u)` the sum of lane `u`'s port enables (`chainTerm`,
`chainDefect`).

* `chain_link_rejects`: an active lane `u₀ + 1` after a lane with `e(u₀) ≠ 1` makes the defect
  vanish on at most `(m + P + 1) / |S|` of the coins, whatever the ports hold.
* `chain_link_complete`: if every enabled port holds the next record and every active lane past
  the first follows a lane with `e = 1`, the defect is zero at every coin.
* `chainDefect_eq`: it is the shift defect plus the last weight times the chain term's extension
  at `τ`; the value `E(ρ)` the check ends with is reduced by `succ_sum` with `f = a`.
* Teeth: `tooth_one_chain_holds`, `tooth_second_chain_breaks` (two active lanes, no port
  enabled: zero shift defect at every coin, `tooth_second_chain_passes_the_link`, and a nonzero
  chain defect).

## 3. Aligned link

Every lane's port word equals entry `u` of the companion; per column, one value `v` at `(τ_b, ρ)`
is claimed on both sides (`alignedVal`).

* `aligned_link_rejects`: a lane whose word differs makes the two values agree on at most
  `(6 + m) / |S|` of the coins `(τ_b, ρ)`.
* `aligned_link_sound`: for any value the prover sends, both claims hold on at most that
  fraction; what remains is the claim batch (`claim_batch_sound`).

## 4. The in-place permutation (`dsig_slab::keccak_in_place`)

* `mle_blocks`: on `r_lo ++ r_hi` a table's extension is the extension over `r_hi` of its blocks'
  extensions at `r_lo` (block `k` is entries `k * 2^|r_lo| ..`). The verifier of
  `KeccakInPlaceCo` rebuilds the GKR's boundary claim from the hosts' values by it, so the GKR's
  instance table is the hosts' port words, with no error term.

* `shiftSummand_compress`: the shift check's summand over the compressed columns is the
  per-column one.
* `shiftW_bits`: the verifier's carry automaton for the shift by `s` is, on Boolean points, the
  relation `[y = x + s]` with no overflow (`shiftW_bits_one`: the successor).
* `mle_shiftTab`: at every `ρ`, `shiftW s ρ y cin` is the multilinear extension in `y` of its
  values on Boolean `y`: the shift-by-`s` analogue of `mle_succTab`.
* Across regions of different lane counts: `shiftW_bits_snd` (at a Boolean `v` the automaton is
  `eq(ρ, v - s)`), `shift_sum` (`N~(ρ) = Σ_v S_s~(ρ, v) f(v)` for any stride), `mle_append_zeros`
  (a point padded with zeros reads the smaller cube), and the two facts the protocol uses:
  `cross_shift_sum` (with both points padded to `n ≥ m, mB` bits, the host's `N~(ρ)` is the sum
  over the *source's* cube of `S_s~(ρ ‖ 0, v) A(v)`) and `shiftEval_restrict` (that summand's
  factor, extended over the source's `mB` variables, is `S_s~(ρ ‖ 0, ρ₂ ‖ 0)` at `ρ₂`, which is
  what the verifier computes). `tooth_cross_shift_unpadded`: summing over the host's cube with the
  source's values unpadded gives another value.

## 5. Teeth (over `Int`)

`tooth_chain_holds`, `tooth_chain_breaks`, `tooth_last_enabled`, `tooth_last_zero_tuple`,
`tooth_aligned_swapped`, `tooth_row_holds`, `tooth_row_breaks` (a broadcast, and a consumer
holding another value). The last-lane tooth with a zero tuple is accepted: an enabled port at
the last lane is refused only because the record's `en` word is nonzero.
-/

namespace PanZk.Zkvm.PortChecks

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing

/-! ## 0. List and sum helpers -/

section Helpers

variable {R : Type} [LawfulCommRing R]

theorem getD_cons_zero' {α : Type} (a : α) (as : List α) (d : α) : (a :: as).getD 0 d = a := by
  simp

theorem getD_cons_succ' {α : Type} (a : α) (as : List α) (i : Nat) (d : α) :
    (a :: as).getD (i + 1) d = as.getD i d := by
  simp

theorem getD_range_map {α : Type} (P : Nat) (f : Nat → α) (d : α) {p : Nat} (hp : p < P) :
    ((List.range P).map f).getD p d = f p := by
  simp [List.getD_eq_getElem?_getD, hp]

/-- `Σ_c γ_c v_c` with the lists read by index. -/
theorem dot_getD : ∀ (γ l : List R),
    dotList γ l = sumTo (fun c => mul (γ.getD c zero) (l.getD c zero)) γ.length
  | [], l => by cases l <;> rfl
  | g :: gs, [] => by
    show (zero : R) = _
    refine (sumTo_eq_zero _ (fun c _ => ?_)).symm
    simp [LawfulCommRing.mul_zero]
  | g :: gs, v :: vs => by
    show add (mul g v) (dotList gs vs) = _
    rw [List.length_cons, sumTo_succ_left', dot_getD gs vs]
    simp

end Helpers

section Compress

variable {R : Type} [LawfulIntegralDomain R]

theorem compress_zero (τb : List R) : compress τb 0 = zero := by
  unfold compress
  have h : (wordBits 0 : Nat → R) = fun _ => zero := funext fun b => by simp [wordBits, bitVal]
  rw [h, mle_const]

theorem getD_map_compress (τb : List R) : ∀ (l : List Nat) (c : Nat),
    (l.map (compress τb)).getD c zero = compress τb (l.getD c 0)
  | [], _ => by simp [compress_zero]
  | x :: xs, 0 => by simp
  | x :: xs, c + 1 => by
    rw [List.map_cons, getD_cons_succ', getD_cons_succ']
    exact getD_map_compress τb xs c

theorem coord_sum (τb γ : List R) (C : Nat) (hγ : γ.length = C) (ws : List Nat) :
    coord τb γ ws = sumTo (fun c => mul (γ.getD c zero) (compress τb (ws.getD c 0))) C := by
  unfold coord
  rw [linComb_eq_dot, zero_add, dot_getD, hγ]
  exact sumTo_congr C (fun c _ => by rw [getD_map_compress])

/-- The port defect, column by column. -/
theorem portDefect_sum (τb γ : List R) (C : Nat) (hγ : γ.length = C) (e p : List Nat) :
    portDefect τb γ e p
      = sumTo (fun c => mul (γ.getD c zero)
          (sub (compress τb (e.getD c 0)) (compress τb (p.getD c 0)))) C := by
  unfold portDefect
  rw [coord_sum τb γ C hγ, coord_sum τb γ C hγ, ← pl_sumTo_sub]
  exact sumTo_congr C (fun c _ => (LawfulCommRing.mul_sub _ _ _).symm)

end Compress

/-! ## 1. The adjacent link -/

section Shift

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The record lane `j - 1`'s port must hold: lane `j`'s record below `2^m`, the zero tuple of
`C` words at `j = 2^m` (the last lane has no next lane). -/
def nextRec (m C : Nat) (rec : Nat → List Nat) (j : Nat) : List Nat :=
  if j < 2 ^ m then rec j else List.replicate C 0

/-- The shift defect at the coins `(τ_b, γ, τ, μ)`: one host of `2^m` lanes, `P` ports, pointer
`u ↦ u + 1` into `nextRec`. -/
def shiftDefect (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (rec : Nat → List Nat) (τb γ τ μ : List R) : R :=
  lookupDefect [m] (fun _ => 0) P en (fun _ u => u + 1) port (nextRec m C rec) τb γ τ μ

/-- **The static defect**: a host of `2^m` lanes and `P` ports, the pointer a fixed function `σ` of
the port's own row into the entries `entry`, which may be another region's records. The shift
link is `σ u = u + s` into `nextRec` (the records, the zero tuple past the last lane); a link to
one fixed row is `σ u = r₀`; a link to another region is `entry` its records. -/
def staticDefect (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (σ : Nat → Nat) (entry : Nat → List Nat) (τb γ τ μ : List R) : R :=
  lookupDefect [m] (fun _ => 0) P en (fun _ u => σ u) port entry τb γ τ μ

/-- **A static link rejects.** If an enabled port of lane `u₀` holds a tuple different from
`entry (σ u₀)`, the static defect vanishes on at most `(6 + C + m + P) · |S|^(n-1)` of the coins
in `S^n`, `n = 6 + C + m + P`, whatever `σ` and `entry` are. -/
theorem static_link_rejects (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (σ : Nat → Nat) (entry : Nat → List Nat) (s₀ u₀ : Nat)
    (hs : s₀ < P) (hu : u₀ < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hle : (entry (σ u₀)).length = C) (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64)
    (hwe : ∀ x ∈ entry (σ u₀), x < 2 ^ 64) (hbad : entry (σ u₀) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (staticDefect m P C en port σ entry ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) :=
  lookup_link_rejects S hS [m] (fun _ => 0) P C en (fun _ u => σ u) port entry s₀ u₀ hs (by simp) hu
    hen hlp hle hwp hwe hbad

/-- A port that differs from row `r₀` of the target: the link to one fixed row. -/
theorem row_link_rejects (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (r₀ s₀ u₀ : Nat) (hs : s₀ < P)
    (hu : u₀ < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hle : (rec r₀).length = C) (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ rec r₀, x < 2 ^ 64)
    (hbad : rec r₀ ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (staticDefect m P C en port (fun _ => r₀) rec ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) :=
  static_link_rejects S hS m P C en port (fun _ => r₀) rec s₀ u₀ hs hu hen hlp hle hwp hwe hbad

/-- A port of a host of `2^m` lanes that differs from lane `u₀ + s` of another region of `2^mB`
lanes (the zero tuple past its last lane). -/
theorem cross_shift_link_rejects (S : List R) (hS : S.Nodup) (m mB P C s : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (recB : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P)
    (hu : u₀ < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hlr : (nextRec mB C recB (u₀ + s)).length = C) (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64)
    (hwr : ∀ x ∈ nextRec mB C recB (u₀ + s), x < 2 ^ 64)
    (hbad : nextRec mB C recB (u₀ + s) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (staticDefect m P C en port (· + s) (nextRec mB C recB) ((z.take (6 + C)).take 6)
          ((z.take (6 + C)).drop 6) ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length
        * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) :=
  static_link_rejects S hS m P C en port (· + s) (nextRec mB C recB) s₀ u₀ hs hu hen hlp hlr hwp hwr hbad

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem hostPt_one (m : Nat) (τ : List R) (hτ : τ.length = m) : hostPt [m] 0 τ = τ := by
  unfold hostPt
  rw [List.take_zero, List.sum_nil, List.drop_zero]
  exact List.take_of_length_le (by simp [hτ])

/-- **The adjacent link rejects.** If an enabled port of lane `u₀` holds a tuple different from
`nextRec (u₀ + 1)` (lane `u₀ + 1`'s record, or the zero tuple at the last lane), the shift defect
vanishes on at most `(6 + C + m + P) · |S|^(n-1)` of the coins in `S^n`,
`n = 6 + C + m + P`. -/
theorem shift_link_rejects (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P)
    (hu : u₀ < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hlr : u₀ + 1 < 2 ^ m → (rec (u₀ + 1)).length = C)
    (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64)
    (hwr : u₀ + 1 < 2 ^ m → ∀ x ∈ rec (u₀ + 1), x < 2 ^ 64)
    (hbad : nextRec m C rec (u₀ + 1) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (shiftDefect m P C en port rec ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) := by
  have hle : (nextRec m C rec (u₀ + 1)).length = C := by
    unfold nextRec
    split
    · exact hlr ‹_›
    · simp
  have hwe : ∀ x ∈ nextRec m C rec (u₀ + 1), x < 2 ^ 64 := by
    unfold nextRec
    split
    · exact hwr ‹_›
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide
  exact lookup_link_rejects S hS [m] (fun _ => 0) P C en (fun _ u => u + 1) port
    (nextRec m C rec) s₀ u₀ hs (by simp) hu hen hlp hle hwp hwe hbad

/-- A port that differs from the next lane's record. -/
theorem shift_link_rejects_next (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P)
    (hnext : u₀ + 1 < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hlr : (rec (u₀ + 1)).length = C) (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64)
    (hwr : ∀ x ∈ rec (u₀ + 1), x < 2 ^ 64) (hbad : rec (u₀ + 1) ≠ port s₀ u₀) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (shiftDefect m P C en port rec ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) :=
  shift_link_rejects S hS m P C en port rec s₀ u₀ hs (by omega) hen hlp (fun _ => hlr) hwp
    (fun _ => hwr) (by unfold nextRec; rw [ite_eq_left hnext]; exact hbad)

/-- An enabled port at the last lane whose tuple is not all zero. -/
theorem shift_link_rejects_last (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (s₀ u₀ : Nat) (hs : s₀ < P)
    (hlast : u₀ + 1 = 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64) (hbad : port s₀ u₀ ≠ List.replicate C 0) :
    ((tuples S ((6 + C) + (m + P))).filter (fun z => decide
        (shiftDefect m P C en port rec ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ ((6 + C) + (m + P)) * S.length ^ ((6 + C) + (m + P)) :=
  shift_link_rejects S hS m P C en port rec s₀ u₀ hs (by omega) hen hlp
    (fun h => absurd h (by omega)) hwp (fun h => absurd h (by omega))
    (by unfold nextRec; rw [ite_eq_right (by omega)]; exact fun h => hbad h.symm)

/-- **Completeness.** If every enabled port holds its target entry, the static defect is zero at
every coin. -/
theorem static_link_complete (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (σ : Nat → Nat) (entry : Nat → List Nat)
    (hok : ∀ s u, s < P → u < 2 ^ m → en s u ≠ zero → port s u = entry (σ u))
    (τb γ τ μ : List R) (hτ : τ.length = m) :
    staticDefect m P C en port σ entry τb γ τ μ = zero := by
  unfold staticDefect lookupDefect
  apply sumTo_eq_zero
  intro s hs
  have hz : mle (fun u => mul (en s u) (portDefect τb γ (entry (σ u)) (port s u))) τ = zero := by
    rw [mle_congr τ (w := fun _ => (zero : R)) ?_, mle_const]
    intro u hu
    by_cases he : en s u = zero
    · show mul (en s u) _ = zero
      rw [he, LawfulCommRing.zero_mul]
    · show mul (en s u) (portDefect τb γ (entry (σ u)) (port s u)) = zero
      rw [hok s u hs (by rw [hτ] at hu; exact hu) he]
      unfold portDefect
      rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
  rw [hostPt_one m τ hτ]
  show mul (μ.getD s zero) (mle (fun u => mul (en s u) (portDefect τb γ (entry (σ u)) (port s u))) τ) = zero
  rw [hz, LawfulCommRing.mul_zero]

/-- The shift link's completeness: every enabled port holds the next record. -/
theorem shift_link_complete (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (rec : Nat → List Nat)
    (hok : ∀ s u, s < P → u < 2 ^ m → en s u ≠ zero → port s u = nextRec m C rec (u + 1))
    (τb γ τ μ : List R) (hτ : τ.length = m) :
    shiftDefect m P C en port rec τb γ τ μ = zero :=
  static_link_complete m P C en port (· + 1) (nextRec m C rec) hok τb γ τ μ hτ

/-- The Rust `shift_summand` without `eq(τ, u)`, on the values it ends with: `en` per port, the
coordinates per port, the next record. `Σ_p μ_p en_p Σ_c γ_c (N_c - P_pc)`. -/
def shiftSummand (P C : Nat) (γ μ enV : List R) (portV : List (List R)) (nextV : List R) : R :=
  sumTo (fun p => mul (mul (μ.getD p zero) (enV.getD p zero))
    (sumTo (fun c => mul (γ.getD c zero)
      (sub (nextV.getD c zero) ((portV.getD p []).getD c zero))) C)) P

/-- Lane `u`'s `en` per port. -/
def laneEn (P : Nat) (en : Nat → Nat → R) (u : Nat) : List R := (List.range P).map (fun p => en p u)

/-- Lane `u`'s compressed coordinates per port. -/
def lanePort (P : Nat) (port : Nat → Nat → List Nat) (τb : List R) (u : Nat) : List (List R) :=
  (List.range P).map (fun p => (port p u).map (compress τb))

/-- Lane `u`'s compressed target entry `entry (σ u)` (the next record for the shift link). -/
def laneEntry (σ : Nat → Nat) (entry : Nat → List Nat) (τb : List R) (u : Nat) : List R :=
  (entry (σ u)).map (compress τb)

omit [DecidableEq R] in
/-- **The static defect is the shift sum-check's hypercube sum**:
`Σ_u eq(τ, u) · shift_summand(lane u's values)`, the target column `entry (σ u)`. -/
theorem staticDefect_cube (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (σ : Nat → Nat) (entry : Nat → List Nat) (τb γ τ μ : List R) (hτ : τ.length = m)
    (hγ : γ.length = C) :
    staticDefect m P C en port σ entry τb γ τ μ
      = sumTo (fun u => mul (eqTab τ u) (shiftSummand P C γ μ (laneEn P en u)
          (lanePort P port τb u) (laneEntry σ entry τb u))) (2 ^ m) := by
  have h0 : staticDefect m P C en port σ entry τb γ τ μ
      = sumTo (fun s => sumTo (fun u => mul (μ.getD s zero) (mul (eqTab τ u)
          (mul (en s u) (portDefect τb γ (entry (σ u)) (port s u))))) (2 ^ m)) P := by
    unfold staticDefect lookupDefect
    apply sumTo_congr
    intro s _
    rw [hostPt_one m τ hτ, ← sum_eq_mul_eq_mle τ, hτ]
    exact (pl_sumTo_mul_left _ _ _).symm
  rw [h0, pl_sumTo_swap]
  apply sumTo_congr
  intro u _
  unfold shiftSummand
  rw [← pl_sumTo_mul_left]
  apply sumTo_congr
  intro p hp
  unfold laneEn lanePort laneEntry
  rw [getD_range_map _ _ _ hp, getD_range_map _ _ _ hp, portDefect_sum τb γ C hγ]
  simp only [getD_map_compress]
  rw [← mul_assoc (μ.getD p zero), mul_comm (μ.getD p zero) (eqTab τ u), mul_assoc,
    ← mul_assoc (μ.getD p zero) (en p u)]

/-- The values the shift check ends with: `en` per port, coordinates per port, next record. -/
abbrev ShiftVals (R : Type) := List R × List (List R) × List R

/-- The shift verifier at the coins `z = (τ_b, γ, τ, μ)` and the challenges `ρ`: the degree-3
sum-check from the claim `0` (prover strategy `Prv z`) passes every round and ends at
`eq(τ, ρ) · shift_summand` of the values `vals z ρ` the prover sends. -/
def shiftAccepts (m P C : Nat) (Prv : List R → List R → UniPoly R)
    (vals : List R → List R → ShiftVals R) (z ρ : List R) : Bool :=
  match scRun (Prv z) (fun _ => 3) [] zero ρ with
  | some c => decide (c = mul (eqPoints ((z.drop (6 + C)).take m) ρ)
      (shiftSummand P C ((z.take (6 + C)).drop 6) ((z.drop (6 + C)).drop m)
        (vals z ρ).1 (vals z ρ).2.1 (vals z ρ).2.2))
  | none => false

/-- **Soundness of the static check** (the shift check of `AdjacentLinkCo`, whatever its pointer
`σ` and target `entry`). If an enabled port of lane `u₀` holds a tuple different from
`entry (σ u₀)`, the coins and challenges `(z, ρ) ∈ S^n × S^m` on which the verifier accepts and
the prover's values at `ρ` are the true ones number at most
`((6 + C + m + P) + 3 m) · |S|^(n + m) / |S|`, `n = 6 + C + m + P`. The adjacent call is
`σ u = u + 1` into `nextRec`. -/
theorem static_check_sound (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (σ : Nat → Nat) (entry : Nat → List Nat) (s₀ u₀ : Nat)
    (hs : s₀ < P) (hu : u₀ < 2 ^ m) (hen : en s₀ u₀ ≠ zero) (hlp : (port s₀ u₀).length = C)
    (hle : (entry (σ u₀)).length = C) (hwp : ∀ x ∈ port s₀ u₀, x < 2 ^ 64)
    (hwe : ∀ x ∈ entry (σ u₀), x < 2 ^ 64) (hbad : entry (σ u₀) ≠ port s₀ u₀)
    (Tsum : List R → List R → R) (G : List R → List R → UniPoly R)
    (hinit : ∀ z, Tsum z [] = staticDefect m P C en port σ entry ((z.take (6 + C)).take 6)
      ((z.take (6 + C)).drop 6) ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m))
    (hG : ∀ z pref x, pref.length < m → (G z pref).eval x = Tsum z (pref ++ [x]))
    (hdeg : ∀ z pref, pref.length < m → (G z pref).coeffs.length ≤ 4)
    (hsum : ∀ z pref, pref.length < m →
      Tsum z pref = add (Tsum z (pref ++ [zero])) (Tsum z (pref ++ [one])))
    (trueVals : List R → List R → ShiftVals R)
    (hfinal : ∀ z ρ, ρ.length = m → Tsum z ρ = mul (eqPoints ((z.drop (6 + C)).take m) ρ)
      (shiftSummand P C ((z.take (6 + C)).drop 6) ((z.drop (6 + C)).drop m)
        (trueVals z ρ).1 (trueVals z ρ).2.1 (trueVals z ρ).2.2))
    (Prv : List R → List R → UniPoly R) (vals : List R → List R → ShiftVals R) :
    ((tuples S (((6 + C) + (m + P)) + m)).filter (fun w =>
        shiftAccepts m P C Prv vals (w.take ((6 + C) + (m + P))) (w.drop ((6 + C) + (m + P)))
        && decide (vals (w.take ((6 + C) + (m + P))) (w.drop ((6 + C) + (m + P)))
          = trueVals (w.take ((6 + C) + (m + P))) (w.drop ((6 + C) + (m + P)))))).length
        * S.length
      ≤ (((6 + C) + (m + P)) + m * 3) * S.length ^ (((6 + C) + (m + P)) + m) := by
  have hA := static_link_rejects S hS m P C en port σ entry s₀ u₀ hs hu hen hlp hle hwp hwe hbad
  refine count_compose S _ m _ (m * 3) _ _ hA (fun z hz hAz => ?_)
  have hlz := tuples_length S _ z hz
  have hclaim : (zero : R) ≠ Tsum z [] := by
    rw [hinit]
    intro h0
    rw [decide_eq_true h0.symm] at hAz
    exact absurd hAz (by decide)
  have hsc := sumcheck_sound S hS m (fun _ => 3) (Tsum z) (G z) (hG z) (hdeg z) (hsum z) (Prv z)
    zero hclaim
  rw [degSum_const _ 3 m 0 (fun _ _ => rfl)] at hsc
  refine Nat.le_trans (Nat.mul_le_mul_right S.length (length_filter_mono (tuples S m) _ _
    (fun ρ hρ hacc => ?_))) hsc
  have hρl := tuples_length S m ρ hρ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  rw [← hlz, List.take_left, List.drop_left] at hacc
  obtain ⟨hacc, htrue⟩ := hacc
  unfold shiftAccepts at hacc
  split at hacc
  · rename_i c hrun
    have hc := of_decide_eq_true hacc
    apply decide_eq_true
    rw [hrun, hc, htrue, ← hfinal z ρ hρl]
  · exact absurd hacc (by decide)

end Shift

/-! ## 2. The successor relation -/

section Successor

variable {R : Type} [LawfulCommRing R]

local instance addAssoc : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance addComm : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩

/-- `Π_{i<k} x_i (1 - y_i)`: the carry runs through bits `0 .. k-1`. -/
def succPre (x y : List R) (k : Nat) : R :=
  prodTo (fun i => mul (x.getD i zero) (sub one (y.getD i zero))) k

/-- `Π_{i>k} eq(x_i, y_i)`. -/
def succSuf (x y : List R) (k : Nat) : R :=
  prodTo (fun i => eqBit (x.getD (k + 1 + i) zero) (y.getD (k + 1 + i) zero)) (x.length - (k + 1))

/-- The term `k`: the carry stops at bit `k`. -/
def succTerm (x y : List R) (k : Nat) : R :=
  mul (mul (mul (succPre x y k) (sub one (x.getD k zero))) (y.getD k zero)) (succSuf x y k)

/-- Rust `successor_eval(x, y)`:
`Σ_k Π_{i<k} x_i (1 - y_i) · (1 - x_k) y_k · Π_{i>k} eq(x_i, y_i)`, low bit first. -/
def succEval (x y : List R) : R := sumTo (succTerm x y) x.length

theorem eqPoints_prod : ∀ (xs ys : List R), xs.length = ys.length →
    eqPoints xs ys = prodTo (fun i => eqBit (xs.getD i zero) (ys.getD i zero)) xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    show mul (eqBit a b) (eqPoints as bs) = _
    rw [List.length_cons, prodTo_succ_left, eqPoints_prod as bs (by simpa using h),
      getD_cons_zero', getD_cons_zero']
    congr 1

theorem succPre_cons (a b : R) (as bs : List R) (k : Nat) :
    succPre (a :: as) (b :: bs) (k + 1) = mul (mul a (sub one b)) (succPre as bs k) := by
  unfold succPre
  rw [prodTo_succ_left, getD_cons_zero', getD_cons_zero']
  congr 1

theorem succSuf_cons (a b : R) (as bs : List R) (k : Nat) :
    succSuf (a :: as) (b :: bs) (k + 1) = succSuf as bs k := by
  unfold succSuf
  rw [List.length_cons, show as.length + 1 - (k + 1 + 1) = as.length - (k + 1) by omega]
  exact prodTo_congr _ (fun i _ => by
    rw [show k + 1 + 1 + i = (k + 1 + i) + 1 by omega, getD_cons_succ', getD_cons_succ'])

theorem succSuf_zero_cons (a b : R) (as bs : List R) (h : as.length = bs.length) :
    succSuf (a :: as) (b :: bs) 0 = eqPoints as bs := by
  unfold succSuf
  rw [List.length_cons, show as.length + 1 - (0 + 1) = as.length by omega, eqPoints_prod as bs h]
  exact prodTo_congr _ (fun i _ => by
    rw [show 0 + 1 + i = i + 1 by omega, getD_cons_succ', getD_cons_succ'])

/-- The recurrence on the low bit: the carry stops at bit 0, or bit 0 is `1 → 0` and the
carry goes on. -/
theorem succEval_cons (a b : R) (as bs : List R) (h : as.length = bs.length) :
    succEval (a :: as) (b :: bs)
      = add (mul (mul (sub one a) b) (eqPoints as bs)) (mul (mul a (sub one b)) (succEval as bs)) := by
  unfold succEval
  rw [List.length_cons, sumTo_succ_left']
  congr 1
  · unfold succTerm
    rw [succSuf_zero_cons a b as bs h, getD_cons_zero', getD_cons_zero']
    show mul (mul (mul one (sub one a)) b) (eqPoints as bs) = _
    rw [one_mul]
  · rw [← pl_sumTo_mul_left]
    apply sumTo_congr
    intro k _
    unfold succTerm
    rw [succPre_cons, succSuf_cons, getD_cons_succ', getD_cons_succ']
    simp only [mul_assoc]

theorem coef_bits (x u : Nat) :
    ((if u % 2 = 1 then bitVal (x % 2 == 1) else sub one (bitVal (x % 2 == 1))) : R)
      = bitVal (decide (u % 2 = x % 2)) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    simp [hx, hu, bitVal, LawfulCommRing.sub_self, LawfulCommRing.sub_zero]

/-- `eq(bits x, u) = [u = x]`. -/
theorem eqTab_bits : ∀ (n x u : Nat), x < 2 ^ n → u < 2 ^ n →
    eqTab ((bitsOf n x).map bitVal : List R) u = bitVal (decide (u = x))
  | 0, x, u, hx, hu => by
    simp at hx hu
    subst hx
    subst hu
    rfl
  | n + 1, x, u, hx, hu => by
    have hp : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
    show mul (if u % 2 = 1 then bitVal (x % 2 == 1) else sub one (bitVal (x % 2 == 1)))
        (eqTab ((bitsOf n (x / 2)).map bitVal) (u / 2)) = _
    rw [coef_bits, eqTab_bits n (x / 2) (u / 2) (by omega) (by omega), bitVal_mul,
      ← Bool.decide_and]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- **At a Boolean second argument the successor is `eq(ρ, v - 1)`** (`0` at `v = 0`). -/
theorem succEval_bits_snd : ∀ (ρ : List R) (v : Nat), v < 2 ^ ρ.length →
    succEval ρ ((bitsOf ρ.length v).map bitVal) = if 0 < v then eqTab ρ (v - 1) else zero
  | [], v, hv => by
    have : v = 0 := by simp at hv; omega
    subst this
    rfl
  | r :: rs, v, hv => by
    have hp : 2 ^ (rs.length + 1) = 2 ^ rs.length * 2 := by rw [Nat.pow_succ]
    have hv' : v < 2 ^ (rs.length + 1) := hv
    have hw : v / 2 < 2 ^ rs.length := by omega
    have hlen : rs.length = ((bitsOf rs.length (v / 2)).map (bitVal (R := R))).length := by
      simp [bitsOf_length]
    have hE : eqPoints rs ((bitsOf rs.length (v / 2)).map bitVal) = eqTab rs (v / 2) := by
      rw [eqPoints_bits rs _ (by rw [bitsOf_length]), bitIndex_bitsOf _ _ hw]
    show succEval (r :: rs) (bitVal (v % 2 == 1) :: (bitsOf rs.length (v / 2)).map bitVal) = _
    rw [succEval_cons r _ rs _ hlen, hE, succEval_bits_snd rs (v / 2) hw]
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · have hb : (v % 2 == 1) = false := by simp [h0]
      rw [hb]
      show add (mul (mul (sub one r) zero) _) (mul (mul r (sub one zero)) _) = _
      rw [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, zero_add, LawfulCommRing.sub_zero,
        mul_one]
      by_cases hv0 : v = 0
      · subst hv0
        simp [LawfulCommRing.mul_zero]
      · have hpos : 0 < v / 2 := by omega
        have e1 : (v - 1) % 2 = 1 := by omega
        have e2 : (v - 1) / 2 = v / 2 - 1 := by omega
        rw [ite_eq_left hpos, ite_eq_left (by omega : 0 < v)]
        show _ = mul (if (v - 1) % 2 = 1 then r else sub one r) (eqTab rs ((v - 1) / 2))
        rw [e1, e2, ite_eq_left rfl]
    · have hb : (v % 2 == 1) = true := by simp [h1]
      rw [hb]
      show add (mul (mul (sub one r) one) _) (mul (mul r (sub one one)) _) = _
      rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, add_zero,
        mul_one]
      have e1 : (v - 1) % 2 = 0 := by omega
      have e2 : (v - 1) / 2 = v / 2 := by omega
      rw [ite_eq_left (by omega : 0 < v)]
      show _ = mul (if (v - 1) % 2 = 1 then r else sub one r) (eqTab rs ((v - 1) / 2))
      rw [e1, e2, ite_eq_right (by decide)]

/-- **On Boolean points the successor is `[y = x + 1]`**, with no wrap at `2^n - 1`. -/
theorem succEval_bits (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    succEval ((bitsOf n x).map bitVal : List R) ((bitsOf n y).map bitVal)
      = bitVal (decide (y = x + 1)) := by
  have hl : ((bitsOf n x).map (bitVal (R := R))).length = n := by simp [bitsOf_length]
  have h := succEval_bits_snd ((bitsOf n x).map (bitVal (R := R))) y (by rw [hl]; exact hy)
  rw [hl] at h
  rw [h]
  by_cases hy0 : 0 < y
  · rw [ite_eq_left hy0, eqTab_bits n x (y - 1) hx (by omega)]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · rw [ite_eq_right hy0, decide_eq_false (by omega)]
    rfl

/-- `N(u) = f(u + 1)` below the last lane, `0` at it. -/
def nextTab (n : Nat) (f : Nat → R) (u : Nat) : R := if u + 1 < 2 ^ n then f (u + 1) else zero

/-- **The lane batch's identity**: `N~(ρ) = Σ_u eq(ρ, u) N(u) = Σ_v S~(ρ, v) f(v)`. -/
theorem succ_sum (ρ : List R) (f : Nat → R) :
    mle (nextTab ρ.length f) ρ
      = sumTo (fun v => mul (succEval ρ ((bitsOf ρ.length v).map bitVal)) (f v))
          (2 ^ ρ.length) := by
  rw [← sum_eq_mul_eq_mle]
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ ρ.length = K + 1 :=
    ⟨2 ^ ρ.length - 1, by have := Nat.two_pow_pos ρ.length; omega⟩
  have hR : sumTo (fun v => mul (succEval ρ ((bitsOf ρ.length v).map bitVal)) (f v)) (K + 1)
      = sumTo (fun u => mul (eqTab ρ u) (f (u + 1))) K := by
    rw [sumTo_succ_left']
    rw [succEval_bits_snd ρ 0 (by omega), ite_eq_right (by omega), LawfulCommRing.zero_mul, zero_add]
    exact sumTo_congr K (fun u hu => by
      rw [succEval_bits_snd ρ (u + 1) (by omega), ite_eq_left (by omega), Nat.add_sub_cancel])
  rw [hK, hR]
  show add (sumTo (fun u => mul (eqTab ρ u) (nextTab ρ.length f u)) K)
    (mul (eqTab ρ K) (nextTab ρ.length f K)) = _
  have hlast : nextTab ρ.length f K = zero := by
    unfold nextTab
    rw [ite_eq_right (by omega)]
  rw [hlast, LawfulCommRing.mul_zero, add_zero]
  exact sumTo_congr K (fun u hu => by
    unfold nextTab
    rw [ite_eq_left (by omega)])

theorem fold_succ (r c S E : R) :
    add (mul r S) (mul c (sub (mul (sub one r) E) (mul r S)))
      = add (mul (mul r (sub one c)) S) (mul (mul (sub one r) c) E) := by
  rw [LawfulCommRing.mul_sub c (mul (sub one r) E) (mul r S), ← mul_assoc c (sub one r) E,
    mul_comm c (sub one r), mul_left_comm' c r S, mul_assoc r (sub one c) S,
    LawfulCommRing.sub_mul one c S, one_mul, LawfulCommRing.mul_sub r S (mul c S)]
  simp only [sub_eq_add_neg]
  ac_rfl

/-- **`S~(ρ, y)` is the multilinear extension in `y`** of `v ↦ S(ρ, bits v)`. -/
theorem mle_succTab : ∀ (ρ y : List R), ρ.length = y.length →
    mle (fun v => succEval ρ ((bitsOf ρ.length v).map bitVal)) y = succEval ρ y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, c :: cs, h => by
    have hl : rs.length = cs.length := by simpa using h
    have hT : ∀ v, succEval (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal)
        = add (mul (mul (sub one r) (bitVal (v % 2 == 1)))
            (eqPoints rs ((bitsOf rs.length (v / 2)).map bitVal)))
          (mul (mul r (sub one (bitVal (v % 2 == 1))))
            (succEval rs ((bitsOf rs.length (v / 2)).map bitVal))) :=
      fun v => succEval_cons r _ rs _ (by simp [bitsOf_length])
    have hfold : foldLow (fun v => succEval (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal)) c
        = fun j => add (mul (mul r (sub one c)) (succEval rs ((bitsOf rs.length j).map bitVal)))
            (mul (mul (sub one r) c) (eqPoints rs ((bitsOf rs.length j).map bitVal))) := by
      funext j
      show add (succEval (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal))
          (mul c (sub (succEval (r :: rs) ((bitsOf (rs.length + 1) (2 * j + 1)).map bitVal))
            (succEval (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal)))) = _
      have b0 : (bitVal ((2 * j) % 2 == 1) : R) = zero := by
        rw [show (2 * j) % 2 = 0 by omega]; rfl
      have b1 : (bitVal ((2 * j + 1) % 2 == 1) : R) = one := by
        rw [show (2 * j + 1) % 2 = 1 by omega]; rfl
      have d0 : (2 * j) / 2 = j := by omega
      have d1 : (2 * j + 1) / 2 = j := by omega
      rw [hT (2 * j), hT (2 * j + 1), b0, b1, d0, d1]
      simp only [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, zero_add, add_zero,
        LawfulCommRing.sub_zero, mul_one, LawfulCommRing.sub_self]
      exact fold_succ r c _ _
    have hE : mle (fun j => eqPoints rs ((bitsOf rs.length j).map bitVal)) cs = eqPoints rs cs := by
      rw [mle_congr cs (w := eqTab rs) (fun j hj => by
        rw [eqPoints_bits rs _ (by rw [bitsOf_length]),
          bitIndex_bitsOf _ _ (by rw [hl]; exact hj)]), mle_eqTab rs cs hl]
    show mle (foldLow (fun v => succEval (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal)) c) cs
      = _
    rw [hfold, mle_add, mle_scale, mle_scale, mle_succTab rs cs hl, hE,
      succEval_cons r c rs cs hl, add_comm]

end Successor

/-! ## 2b. One chain -/

section Chain

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The chain term of lane `u`: `a(u + 1) · (1 - e(u))`, nonzero when the next lane is active and
the lane's enables do not sum to one. -/
def chainTerm (m : Nat) (act e : Nat → R) (u : Nat) : R := mul (nextTab m act u) (sub one (e u))

/-- Slot `s` of a chain host's defect at the row point `τ`: a port's below `P`, the chain term's
at `P`. -/
def chainSlot (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (rec : Nat → List Nat)
    (act e : Nat → R) (τb γ τ : List R) (s : Nat) : R :=
  if s < P then mle (fun u => mul (en s u) (portDefect τb γ (nextRec m C rec (u + 1)) (port s u))) τ
  else mle (chainTerm m act e) τ

/-- **The defect of a chain host** at the coins `(τ_b, γ, τ, μ)`, `μ` of `P + 1` weights: the
Rust `shift_summand` of a host with `chain`, summed against `eq(τ, ·)`. -/
def chainDefect (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (rec : Nat → List Nat)
    (act e : Nat → R) (τb γ τ μ : List R) : R :=
  sumTo (fun s => mul (μ.getD s zero) (chainSlot m P C en port rec act e τb γ τ s)) (P + 1)

omit [DecidableEq R] in
/-- The chain defect is the shift defect plus the last weight times the chain term at `τ`. -/
theorem chainDefect_eq (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (rec : Nat → List Nat) (act e : Nat → R) (τb γ τ μ : List R) (hτ : τ.length = m) :
    chainDefect m P C en port rec act e τb γ τ μ
      = add (shiftDefect m P C en port rec τb γ τ μ) (mul (μ.getD P zero) (mle (chainTerm m act e) τ)) := by
  unfold chainDefect shiftDefect lookupDefect
  show add (sumTo (fun s => mul (μ.getD s zero) (chainSlot m P C en port rec act e τb γ τ s)) P)
      (mul (μ.getD P zero) (chainSlot m P C en port rec act e τb γ τ P)) = _
  congr 1
  · refine sumTo_congr P (fun s hs => ?_)
    show mul (μ.getD s zero) (chainSlot m P C en port rec act e τb γ τ s) = _
    unfold chainSlot
    rw [ite_eq_left hs, hostPt_one m τ hτ]
  · unfold chainSlot
    rw [ite_eq_right (Nat.lt_irrefl P)]

/-- **The single-chain check rejects.** If lane `u₀ + 1` is active and the enables of lane `u₀`
do not sum to one (no port of it is enabled), the chain defect vanishes on at most
`(m + P + 1) · |S|^(n-1)` of the coins in `S^n`, `n = 6 + C + m + P + 1`, whatever the ports and
records hold. -/
theorem chain_link_rejects (S : List R) (hS : S.Nodup) (m P C : Nat) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (act e : Nat → R) (u₀ : Nat)
    (hu : u₀ + 1 < 2 ^ m) (hact : act (u₀ + 1) ≠ zero) (he : e u₀ ≠ one) :
    ((tuples S ((6 + C) + (m + (P + 1)))).filter (fun z => decide
        (chainDefect m P C en port rec act e ((z.take (6 + C)).take 6) ((z.take (6 + C)).drop 6)
          ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))).length * S.length
      ≤ (m + (P + 1)) * S.length ^ ((6 + C) + (m + (P + 1))) := by
  have hterm : chainTerm m act e u₀ ≠ zero := by
    unfold chainTerm nextTab
    rw [ite_eq_left hu]
    exact LawfulIntegralDomain.mul_ne_zero hact (fun h => he (eq_of_sub_eq_zero h).symm)
  have key : ∀ cz, cz ∈ tuples S (6 + C) →
      ((tuples S (m + (P + 1))).filter (fun s => decide (chainDefect m P C en port rec act e
        (((cz ++ s).take (6 + C)).take 6) (((cz ++ s).take (6 + C)).drop 6)
        (((cz ++ s).drop (6 + C)).take m) (((cz ++ s).drop (6 + C)).drop m) = zero))).length * S.length
      ≤ (m + (P + 1)) * S.length ^ (m + (P + 1)) := by
    intro cz hcz
    have hlc := tuples_length S _ cz hcz
    have hc1 : (tuples S (m + (P + 1))).filter (fun s => decide (chainDefect m P C en port rec act e
          (((cz ++ s).take (6 + C)).take 6) (((cz ++ s).take (6 + C)).drop 6)
          (((cz ++ s).drop (6 + C)).take m) (((cz ++ s).drop (6 + C)).drop m) = zero))
        = (tuples S (m + (P + 1))).filter (fun s => decide (chainDefect m P C en port rec act e
          (cz.take 6) (cz.drop 6) (s.take m) (s.drop m) = zero)) := by
      apply List.filter_congr
      intro s _
      rw [← hlc, List.take_left, List.drop_left]
    rw [hc1]
    refine count_compose S m (P + 1) m (P + 1) (fun τ => decide (mle (chainTerm m act e) τ = zero)) _
      (mle_zero_count S hS (chainTerm m act e) m ⟨u₀, by omega, hterm⟩) (fun τ hτ hAτ => ?_)
    have hlτ := tuples_length S _ τ hτ
    have hne : mle (chainTerm m act e) τ ≠ zero := fun h0 => by
      rw [decide_eq_true h0] at hAτ; exact absurd hAτ (by decide)
    let f : Nat → R := chainSlot m P C en port rec act e (cz.take 6) (cz.drop 6) τ
    have hc2 : (tuples S (P + 1)).filter (fun s => decide (chainDefect m P C en port rec act e
          (cz.take 6) (cz.drop 6) ((τ ++ s).take m) ((τ ++ s).drop m) = zero))
        = (tuples S (P + 1)).filter (fun μ => decide (linComb zero ((List.range (P + 1)).map f) μ = zero)) := by
      apply List.filter_congr
      intro μ hμ
      have h1 : (τ ++ μ).take m = τ := by rw [← hlτ, List.take_left]
      have h2 : (τ ++ μ).drop m = μ := by rw [← hlτ, List.drop_left]
      rw [h1, h2, linComb_range f (P + 1) μ (tuples_length S (P + 1) μ hμ)]
      rfl
    rw [hc2]
    have hlen : ((List.range (P + 1)).map f).length = P + 1 := by simp
    have hlin := lin_zero_count S hS ((List.range (P + 1)).map f)
      ⟨f P, List.mem_map.mpr ⟨P, List.mem_range.mpr (Nat.lt_succ_self P), rfl⟩, by
        show chainSlot m P C en port rec act e (cz.take 6) (cz.drop 6) τ P ≠ zero
        unfold chainSlot
        rw [ite_eq_right (Nat.lt_irrefl P)]
        exact hne⟩
    rw [hlen] at hlin
    exact hlin
  have hf : (tuples S (6 + C)).filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ h => Bool.noConfusion h)
  have h0 := count_compose S (6 + C) (m + (P + 1)) 0 (m + (P + 1)) (fun _ => false)
    (fun z => decide (chainDefect m P C en port rec act e ((z.take (6 + C)).take 6)
      ((z.take (6 + C)).drop 6) ((z.drop (6 + C)).take m) ((z.drop (6 + C)).drop m) = zero))
    (by rw [hf]; simp) (fun cz hcz _ => key cz hcz)
  rwa [Nat.zero_add] at h0

/-- **Completeness.** If every enabled port holds the next record and every active lane past the
first follows a lane whose enables sum to one, the chain defect is zero at every coin. -/
theorem chain_link_complete (m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (rec : Nat → List Nat) (act e : Nat → R)
    (hok : ∀ s u, s < P → u < 2 ^ m → en s u ≠ zero → port s u = nextRec m C rec (u + 1))
    (hchain : ∀ u, u + 1 < 2 ^ m → act (u + 1) ≠ zero → e u = one)
    (τb γ τ μ : List R) (hτ : τ.length = m) :
    chainDefect m P C en port rec act e τb γ τ μ = zero := by
  rw [chainDefect_eq m P C en port rec act e τb γ τ μ hτ,
    shift_link_complete m P C en port rec hok τb γ τ μ hτ]
  have hz : mle (chainTerm m act e) τ = zero := by
    rw [mle_congr τ (w := fun _ => (zero : R)) ?_, mle_const]
    intro u _
    show mul (nextTab m act u) (sub one (e u)) = zero
    unfold nextTab
    by_cases h : u + 1 < 2 ^ m
    · rw [ite_eq_left h]
      by_cases ha : act (u + 1) = zero
      · rw [ha, LawfulCommRing.zero_mul]
      · rw [hchain u h ha, LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
    · rw [ite_eq_right h, LawfulCommRing.zero_mul]
  rw [hz, LawfulCommRing.mul_zero, add_zero]

end Chain

/-! ## 3. The aligned link -/

section Aligned

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- `x_τ~(ρ)`: a column of words, one per lane, compressed at `τ_b` and extended at `ρ`. -/
def alignedVal (τb ρ : List R) (col : Nat → Nat) : R := mle (fun u => compress τb (col u)) ρ

/-- **The aligned link rejects.** If the host's word of lane `u₀` differs from the companion's
entry `u₀` (same column), the two compressed values at `(τ_b, ρ)` agree on at most
`(6 + m) · |S|^(5 + m)` of the coins in `S^(6 + m)`. -/
theorem aligned_link_rejects (S : List R) (hS : S.Nodup) (m : Nat) (host comp : Nat → Nat)
    (u₀ : Nat) (hu : u₀ < 2 ^ m) (hh : host u₀ < 2 ^ 64) (hc : comp u₀ < 2 ^ 64)
    (hne : host u₀ ≠ comp u₀) :
    ((tuples S (6 + m)).filter (fun z => decide
        (alignedVal (z.take 6) (z.drop 6) host = alignedVal (z.take 6) (z.drop 6) comp))).length
        * S.length
      ≤ (6 + m) * S.length ^ (6 + m) := by
  obtain ⟨b, hb, hbne⟩ := wordBits_differ (R := R) hh hc hne
  let diff : Nat → R := fun x => sub (wordBits (host u₀) x) (wordBits (comp u₀) x)
  refine count_compose S 6 m 6 m (fun τb => decide (mle diff τb = zero)) _
    (mle_zero_count S hS diff 6 ⟨b, hb, hbne⟩) (fun τb hτ hA => ?_)
  have hlτ := tuples_length S 6 τb hτ
  let tab : Nat → R := fun u => sub (compress τb (host u)) (compress τb (comp u))
  have htab : tab u₀ ≠ zero := by
    show sub (mle (wordBits (host u₀)) τb) (mle (wordBits (comp u₀)) τb) ≠ zero
    rw [← mle_sub]
    intro h0
    rw [decide_eq_true h0] at hA
    exact absurd hA (by decide)
  have hcg : (tuples S m).filter (fun s => decide
        (alignedVal ((τb ++ s).take 6) ((τb ++ s).drop 6) host
          = alignedVal ((τb ++ s).take 6) ((τb ++ s).drop 6) comp))
      = (tuples S m).filter (fun ρ => decide (mle tab ρ = zero)) := by
    apply List.filter_congr
    intro s _
    rw [← hlτ, List.take_left, List.drop_left]
    have e : mle tab s = sub (mle (fun u => compress τb (host u)) s)
        (mle (fun u => compress τb (comp u)) s) := mle_sub _ _ _
    rw [e]
    unfold alignedVal
    exact decide_eq_decide.mpr
      ⟨fun h => by rw [h, LawfulCommRing.sub_self], fun h => eq_of_sub_eq_zero h⟩
  rw [hcg]
  exact mle_zero_count S hS tab m ⟨u₀, hu, htab⟩

/-- **The aligned check.** For any value `v z` the prover sends at the coins `z = (τ_b, ρ)`, the
host claim `x_τ~(ρ) = v` and the companion claim `y_τ~(ρ) = v` both hold on at most
`(6 + m) / |S|` of the coins. -/
theorem aligned_link_sound (S : List R) (hS : S.Nodup) (m : Nat) (host comp : Nat → Nat)
    (u₀ : Nat) (hu : u₀ < 2 ^ m) (hh : host u₀ < 2 ^ 64) (hc : comp u₀ < 2 ^ 64)
    (hne : host u₀ ≠ comp u₀) (v : List R → R) :
    ((tuples S (6 + m)).filter (fun z =>
        decide (alignedVal (z.take 6) (z.drop 6) host = v z)
          && decide (alignedVal (z.take 6) (z.drop 6) comp = v z))).length * S.length
      ≤ (6 + m) * S.length ^ (6 + m) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun z _ h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact decide_eq_true (h.1.trans h.2.symm))))
    (aligned_link_rejects S hS m host comp u₀ hu hh hc hne)

end Aligned

/-! ## 4. Teeth, over `Int`, two lanes (`m = 1`), one port, one-word records -/

section Blocks

variable {R : Type} [LawfulCommRing R]

/-! ## 4b. The in-place permutation: the instance table is the hosts' blocks

`dsig_slab::keccak_in_place::KeccakInPlaceCo` runs one Keccak-GKR whose instance table is every
permutation port's words, block `b` (a host's `2^m` lanes) at an offset `k * 2^m`. The GKR ends in a
claim on the table's extension at `(r_lo, r_hi)`; the verifier rebuilds it from each block's
extension at `r_lo` weighted by `eq(r_hi, k)` (and the padding's). `mle_blocks` is that identity:
binding the low variables first leaves, over the high index `k`, the extension of block `k`. -/

theorem foldAll_append : ∀ (a b : List R) (v : Nat → R), foldAll v (a ++ b) = foldAll (foldAll v a) b
  | [], _, _ => rfl
  | r :: a, b, v => foldAll_append a b (foldLow v r)

/-- Binding `rs` at index `k` is the extension of the `k`-th block of `2^|rs|` entries. -/
theorem foldAll_shift : ∀ (rs : List R) (v : Nat → R) (k : Nat),
    foldAll v rs k = foldAll (fun u => v (k * 2 ^ rs.length + u)) rs 0
  | [], v, k => by simp [foldAll]
  | r :: rs, v, k => by
    simp only [foldAll, List.length_cons]
    rw [foldAll_shift rs (foldLow v r) k, foldAll_shift rs (foldLow (fun u => v (k * 2 ^ (rs.length + 1) + u)) r) 0]
    congr 1
    funext u
    have h1 : k * 2 ^ (rs.length + 1) + 2 * (0 * 2 ^ rs.length + u) = 2 * (k * 2 ^ rs.length + u) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; generalize k * 2 ^ rs.length = x; omega
    have h2 : k * 2 ^ (rs.length + 1) + (2 * (0 * 2 ^ rs.length + u) + 1) = 2 * (k * 2 ^ rs.length + u) + 1 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; generalize k * 2 ^ rs.length = x; omega
    simp only [foldLow, h1, h2]

/-- **The block decomposition of a multilinear extension.** On `r_lo ++ r_hi` the extension of `v`
is the extension over `r_hi` of the blocks' extensions at `r_lo`, block `k` being
`v (k * 2^|r_lo| + ·)`. -/
theorem mle_blocks (v : Nat → R) (rlo rhi : List R) :
    mle v (rlo ++ rhi) = mle (fun k => mle (fun u => v (k * 2 ^ rlo.length + u)) rlo) rhi := by
  unfold mle
  rw [foldAll_append]
  congr 1
  funext k
  exact foldAll_shift rlo v k

end Blocks

section Strides

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-! ## 4c. Static links: the compressed shift check and the shift by `s`

`AdjacentLinkCo` sum-checks the summand over the columns compressed first
(`P_p = Σ_c γ_c P_pc`, `N = Σ_c γ_c N_c`): `shiftSummand_compress` says that is the per-column
summand `shift_check_sound` is about. With `shift = s` a port of lane `u` names the record of lane
`u + s`; the verifier's `shift_eval` is a two-state carry automaton over the bits (`shiftW`, read
from the low bit), and `shiftW_bits` says that on Boolean points it is `[y = x + s]` with no
overflow (`s = 1` is the successor of `succEval`). -/

theorem sumTo_sub' (f g : Nat → R) : ∀ n, sumTo (fun i => sub (f i) (g i)) n = sub (sumTo f n) (sumTo g n)
  | 0 => (LawfulCommRing.sub_self zero).symm
  | n + 1 => by
    simp only [sumTo]
    rw [sumTo_sub' f g n, LawfulCommRing.add_sub_sub_comm]

/-- **The compressed summand is the per-column one.** -/
theorem shiftSummand_compress (P C : Nat) (γ μ enV : List R) (portV : List (List R)) (nextV : List R) :
    shiftSummand P C γ μ enV portV nextV =
      sumTo (fun p => mul (mul (μ.getD p zero) (enV.getD p zero))
        (sub (sumTo (fun c => mul (γ.getD c zero) (nextV.getD c zero)) C)
          (sumTo (fun c => mul (γ.getD c zero) ((portV.getD p []).getD c zero)) C))) P := by
  unfold shiftSummand
  apply sumTo_congr
  intro p _
  congr 1
  rw [← sumTo_sub']
  apply sumTo_congr
  intro c _
  exact LawfulCommRing.mul_sub _ _ _

/-- The carry automaton from the low bit: the weight of the runs from carry `cin` to carry `0` past
the last bit, bit `i` of `s` added at bit `i`. -/
def shiftW : Nat → List R → List R → Bool → R
  | _, [], _, cin => if cin then zero else one
  | _, _ :: _, [], _ => zero
  | s, x :: xs, y :: ys, cin =>
    if (s % 2 == 1) == cin then
      -- adds `0` or `2` at this bit: `y_i = x_i`, the carry stays `cin`
      mul (eqBit x y) (shiftW (s / 2) xs ys cin)
    else
      -- adds `1`: `0 -> 1` with no carry, `1 -> 0` with a carry
      add (mul (mul (sub one x) y) (shiftW (s / 2) xs ys false)) (mul (mul x (sub one y)) (shiftW (s / 2) xs ys true))

/-- `S_s~(x, y)`: `0` when `s` does not fit the bits (Rust `shift_eval`). -/
def shiftEval (s : Nat) (x y : List R) : R := if s < 2 ^ x.length then shiftW s x y false else zero

theorem bitVal_mul (a b : Bool) : mul (bitVal a : R) (bitVal b) = bitVal (a && b) := by
  cases a <;> cases b <;> simp [bitVal, LawfulCommRing.mul_one, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]

theorem one_sub_bitVal (a : Bool) : sub one (bitVal a : R) = bitVal (!a) := by
  cases a <;> simp [bitVal, LawfulCommRing.sub_self, LawfulCommRing.sub_zero]

theorem eqBit_bitVal (a b : Bool) : eqBit (bitVal a : R) (bitVal b) = bitVal (a == b) := by
  unfold eqBit
  rw [one_sub_bitVal, one_sub_bitVal, bitVal_mul, bitVal_mul]
  cases a <;> cases b <;> simp [bitVal, LawfulCommRing.add_zero, LawfulCommRing.zero_add]

theorem bitVal_add_excl (a b : Bool) (h : ¬ (a ∧ b)) : add (bitVal a : R) (bitVal b) = bitVal (a || b) := by
  cases a <;> cases b <;> simp_all [bitVal, LawfulCommRing.add_zero, LawfulCommRing.zero_add]

/-- **On Boolean points the automaton is the shift relation**: from carry `cin`, `y = x + s mod 2^n
+ cin` with no overflow. -/
theorem shiftW_bits : ∀ (n x y s : Nat) (cin : Bool), x < 2 ^ n → y < 2 ^ n →
    shiftW s ((bitsOf n x).map bitVal : List R) ((bitsOf n y).map bitVal) cin =
      bitVal (decide (y = x + s % 2 ^ n + cin.toNat))
  | 0, x, y, s, cin, hx, hy => by
    have : x = 0 := by simpa using hx
    have : y = 0 := by simpa using hy
    subst_vars
    cases cin <;> simp [shiftW, bitsOf, bitVal, Nat.mod_one]
  | n + 1, x, y, s, cin, hx, hy => by
    have hx' : x / 2 < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
    have hy' : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
    have hs : s % 2 ^ (n + 1) = s % 2 + 2 * (s / 2 % 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    simp only [bitsOf, List.map_cons, shiftW]
    have ih := fun c => shiftW_bits n (x / 2) (y / 2) (s / 2) c hx' hy'
    rw [ih, ih, ih]
    have hP : 0 < 2 ^ n := Nat.two_pow_pos n
    generalize hq : s / 2 % 2 ^ n = q at hs
    have hq' : q < 2 ^ n := by rw [← hq]; exact Nat.mod_lt _ hP
    rw [hs]
    split
    · rename_i hc
      rw [eqBit_bitVal, bitVal_mul]
      congr 1
      rw [Bool.eq_iff_iff]
      rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;>
      rcases Nat.mod_two_eq_zero_or_one s with h3 | h3 <;>
      cases cin <;> simp [h1, h2, h3, Bool.toNat] at hc ⊢ <;> omega
    · rename_i hc
      rw [one_sub_bitVal, one_sub_bitVal, bitVal_mul, bitVal_mul, bitVal_mul, bitVal_mul,
        bitVal_add_excl _ _ (by intro ⟨h1, h2⟩; simp at h1 h2; omega)]
      congr 1
      rw [Bool.eq_iff_iff]
      rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;>
      rcases Nat.mod_two_eq_zero_or_one s with h3 | h3 <;>
      cases cin <;> simp [h1, h2, h3, Bool.toNat] at hc ⊢ <;> omega

/-- The successor is the shift by `1`. -/
theorem shiftW_bits_one (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hn : 1 < 2 ^ n) :
    shiftW 1 ((bitsOf n x).map bitVal : List R) ((bitsOf n y).map bitVal) false = bitVal (decide (y = x + 1)) := by
  rw [shiftW_bits n x y 1 false hx hy, Nat.mod_eq_of_lt hn]
  rfl

theorem one_sub_one_sub (r : R) : sub one (sub one r) = r := by
  rw [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.sub_eq_add_neg, neg_add, neg_neg,
    ← LawfulCommRing.add_assoc, ← LawfulCommRing.sub_eq_add_neg, LawfulCommRing.sub_self,
    LawfulCommRing.zero_add]

/-- `eq(r, ·)` folds at `c` to `eq(r, c)`. -/
theorem fold_eqBit (r c W : R) :
    add (mul (eqBit r zero) W) (mul c (sub (mul (eqBit r one) W) (mul (eqBit r zero) W)))
      = mul (eqBit r c) W := by
  have e0 : eqBit r zero = sub one r := by
    unfold eqBit
    rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_zero, LawfulCommRing.mul_one, LawfulCommRing.zero_add]
  have e1 : eqBit r one = r := by
    unfold eqBit
    rw [LawfulCommRing.mul_one, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
  have h := fold_succ (sub one r) c W W
  rw [one_sub_one_sub] at h
  rw [e0, e1, h]
  unfold eqBit
  rw [LawfulCommRing.right_distrib, LawfulCommRing.add_comm]

/-- **`S_s~(ρ, y)` is the multilinear extension in `y`** of `v ↦ S_s~(ρ, bits v)`, at every `ρ`,
from either carry: the shift-by-`s` analogue of `mle_succTab`, so the verifier's carry automaton
is the extension the lane batch's last round needs. -/
theorem mle_shiftTab : ∀ (s : Nat) (cin : Bool) (ρ y : List R), ρ.length = y.length →
    mle (fun v => shiftW s ρ ((bitsOf ρ.length v).map bitVal) cin) y = shiftW s ρ y cin
  | _, _, [], [], _ => rfl
  | _, _, [], _ :: _, h => by simp at h
  | _, _, _ :: _, [], h => by simp at h
  | s, cin, r :: rs, c :: cs, h => by
    have hl : rs.length = cs.length := by simpa using h
    have hT : ∀ v, shiftW s (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal) cin
        = shiftW s (r :: rs) (bitVal (v % 2 == 1) :: (bitsOf rs.length (v / 2)).map bitVal) cin :=
      fun _ => rfl
    have b0 : ∀ j, (bitVal ((2 * j) % 2 == 1) : R) = zero := fun j => by
      rw [show (2 * j) % 2 = 0 by omega]; rfl
    have b1 : ∀ j, (bitVal ((2 * j + 1) % 2 == 1) : R) = one := fun j => by
      rw [show (2 * j + 1) % 2 = 1 by omega]; rfl
    have d0 : ∀ j, (2 * j) / 2 = j := fun j => by omega
    have d1 : ∀ j, (2 * j + 1) / 2 = j := fun j => by omega
    show mle (foldLow (fun v => shiftW s (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal) cin) c) cs = _
    by_cases hc : ((s % 2 == 1) == cin) = true
    · have hfold : foldLow (fun v => shiftW s (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal) cin) c
          = fun j => mul (eqBit r c) (shiftW (s / 2) rs ((bitsOf rs.length j).map bitVal) cin) := by
        funext j
        show add (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal) cin)
            (mul c (sub (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j + 1)).map bitVal) cin)
              (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal) cin))) = _
        rw [hT (2 * j), hT (2 * j + 1), b0, b1, d0, d1]
        simp only [shiftW, hc, ite_true]
        exact fold_eqBit r c _
      rw [hfold, mle_scale, mle_shiftTab (s / 2) cin rs cs hl]
      simp only [shiftW, hc, ite_true]
    · have hfold : foldLow (fun v => shiftW s (r :: rs) ((bitsOf (rs.length + 1) v).map bitVal) cin) c
          = fun j => add (mul (mul r (sub one c)) (shiftW (s / 2) rs ((bitsOf rs.length j).map bitVal) true))
              (mul (mul (sub one r) c) (shiftW (s / 2) rs ((bitsOf rs.length j).map bitVal) false)) := by
        funext j
        show add (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal) cin)
            (mul c (sub (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j + 1)).map bitVal) cin)
              (shiftW s (r :: rs) ((bitsOf (rs.length + 1) (2 * j)).map bitVal) cin))) = _
        rw [hT (2 * j), hT (2 * j + 1), b0, b1, d0, d1]
        simp only [shiftW, hc, ite_false, Bool.false_eq_true]
        simp only [LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, zero_add, add_zero,
          LawfulCommRing.sub_zero, mul_one, LawfulCommRing.sub_self]
        exact fold_succ r c _ _
      rw [hfold, mle_add, mle_scale, mle_scale, mle_shiftTab (s / 2) true rs cs hl,
        mle_shiftTab (s / 2) false rs cs hl]
      simp only [shiftW, hc, ite_false, Bool.false_eq_true]
      exact LawfulCommRing.add_comm _ _

end Strides

/-! ## 4d. A shift into a region of another lane count

`AdjacentLinkCo` with `StaticTarget::Shift(s)` and a source of `2^mB` lanes, the host of `2^m`:
`N(ρ)` is reduced by one degree-2 sum-check over the source's `mB` variables of
`S_s~(pad(ρ, n), v) A(v)`, `n = max(m, mB)`, ending at `ρ₂` with
`shift_eval(pad(ρ, n), pad(ρ₂, n), s) · A~(ρ₂)`. `cross_shift_sum` is the sum's identity and
`shiftEval_restrict` the last round's factor. -/

section Padded
variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
set_option linter.unusedSectionVars false

theorem eqBit_one' (r : R) : eqBit r one = r := by
  unfold eqBit
  rw [LawfulCommRing.mul_one, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem eqBit_zero' (r : R) : eqBit r zero = sub one r := by
  unfold eqBit
  rw [LawfulCommRing.mul_zero, LawfulCommRing.sub_zero, LawfulCommRing.mul_one, LawfulCommRing.zero_add]

/-- **At a Boolean second argument the automaton is `eq(ρ, v - s - cin)`**, `0` when `v < s + cin`
(`s` modulo `2^|ρ|`): the shift-by-`s` analogue of `succEval_bits_snd`. -/
theorem shiftW_bits_snd : ∀ (ρ : List R) (s v : Nat) (cin : Bool), v < 2 ^ ρ.length →
    shiftW s ρ ((bitsOf ρ.length v).map bitVal) cin =
      if s % 2 ^ ρ.length + cin.toNat ≤ v then eqTab ρ (v - s % 2 ^ ρ.length - cin.toNat) else zero
  | [], s, v, cin, hv => by
    have : v = 0 := by simp at hv; omega
    subst this
    cases cin <;> simp [shiftW, bitsOf, Nat.mod_one, eqTab]
  | r :: rs, s, v, cin, hv => by
    have hp : 2 ^ (rs.length + 1) = 2 ^ rs.length * 2 := by rw [Nat.pow_succ]
    have hv' : v < 2 ^ (rs.length + 1) := hv
    have hw : v / 2 < 2 ^ rs.length := by omega
    have hs : s % 2 ^ (rs.length + 1) = s % 2 + 2 * (s / 2 % 2 ^ rs.length) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have ih := fun c => shiftW_bits_snd rs (s / 2) (v / 2) c hw
    show shiftW s (r :: rs) (bitVal (v % 2 == 1) :: (bitsOf rs.length (v / 2)).map bitVal) cin = _
    simp only [shiftW, List.length_cons]
    rw [hs, ih, ih, ih]
    generalize s / 2 % 2 ^ rs.length = q
    have eT : ∀ x, eqTab (r :: rs) x = mul (if x % 2 = 1 then r else sub one r) (eqTab rs (x / 2)) :=
      fun _ => rfl
    rw [eT]
    rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2 <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs2 | hs2 <;>
    cases cin <;>
    simp only [hv2, hs2, Bool.toNat, Bool.cond_true, Bool.cond_false, beq_self_eq_true, Nat.zero_ne_one,
      Nat.one_ne_zero, beq_iff_eq, bitVal, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
      decide_true, decide_false, eqBit_one', eqBit_zero', LawfulCommRing.sub_zero, LawfulCommRing.sub_self,
      LawfulCommRing.mul_one, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, LawfulCommRing.one_mul,
      LawfulCommRing.add_zero, LawfulCommRing.zero_add] <;>
    all_goals
      try simp only [show ((0 : Nat) == 1) = false from rfl, ite_true]
      repeat' split
      all_goals first
        | rfl
        | exact LawfulCommRing.mul_zero _
        | (exfalso; omega)
        | (congr 1; congr 1; omega)

theorem sumTo_split (f : Nat → R) (a : Nat) : ∀ k,
    sumTo f (a + k) = add (sumTo f a) (sumTo (fun l => f (a + l)) k)
  | 0 => (LawfulCommRing.add_zero _).symm
  | k + 1 => by
    show add (sumTo f (a + k)) (f (a + k)) = add (sumTo f a) (add (sumTo (fun l => f (a + l)) k) (f (a + k)))
    rw [sumTo_split f a k, LawfulCommRing.add_assoc]

theorem sumTo_shift_index (g : Nat → R) (K : Nat) : ∀ s,
    sumTo (fun v => if s ≤ v then g (v - s) else zero) (s + K) = sumTo g K
  | 0 => by
    rw [Nat.zero_add]
    exact sumTo_congr K (fun v _ => by rw [if_pos (Nat.zero_le v), Nat.sub_zero])
  | s + 1 => by
    rw [show s + 1 + K = (s + K) + 1 by omega, sumTo_succ_left', if_neg (by omega), LawfulCommRing.zero_add,
      ← sumTo_shift_index g K s]
    apply sumTo_congr
    intro v _
    by_cases h : s ≤ v
    · rw [if_pos (by omega), if_pos h]
      congr 1
      omega
    · rw [if_neg (by omega), if_neg h]

/-- **The shift check's lane identity, for any stride**: `N~(ρ) = Σ_v S_s~(ρ, v) f(v)` for
`N(u) = f(u + s)` below the last lane and `0` past it (`succ_sum` is `s = 1`). -/
theorem shift_sum (ρ : List R) (s : Nat) (f : Nat → R) :
    mle (fun u => if u + s < 2 ^ ρ.length then f (u + s) else zero) ρ
      = sumTo (fun v => mul (shiftEval s ρ ((bitsOf ρ.length v).map bitVal)) (f v)) (2 ^ ρ.length) := by
  rw [← sum_eq_mul_eq_mle]
  by_cases hs : s < 2 ^ ρ.length
  · obtain ⟨K, hK⟩ : ∃ K, 2 ^ ρ.length = s + K := ⟨2 ^ ρ.length - s, by omega⟩
    have hR : sumTo (fun v => mul (shiftEval s ρ ((bitsOf ρ.length v).map bitVal)) (f v)) (2 ^ ρ.length)
        = sumTo (fun u => mul (eqTab ρ u) (f (u + s))) K := by
      rw [hK, ← sumTo_shift_index _ K s]
      apply sumTo_congr
      intro v hv
      have hv' : v < 2 ^ ρ.length := by omega
      unfold shiftEval
      rw [if_pos hs, shiftW_bits_snd ρ s v false hv', Nat.mod_eq_of_lt hs]
      simp only [Bool.toNat_false, Nat.add_zero, Nat.sub_zero]
      by_cases h : s ≤ v
      · rw [if_pos h, if_pos h, Nat.sub_add_cancel h]
      · rw [if_neg h, if_neg h, LawfulCommRing.zero_mul]
    rw [hR, show 2 ^ ρ.length = K + s by omega, sumTo_split,
      sumTo_eq_zero s (fun l hl => by rw [if_neg (by omega), LawfulCommRing.mul_zero]), LawfulCommRing.add_zero]
    exact sumTo_congr K (fun u hu => by rw [if_pos (by omega)])
  · rw [sumTo_eq_zero _ (fun u _ => by rw [if_neg (by omega), LawfulCommRing.mul_zero]),
      sumTo_eq_zero _ (fun v _ => by unfold shiftEval; rw [if_neg hs, LawfulCommRing.zero_mul])]

/-- `eq(0…0, u) = [u = 0]`. -/
theorem eqTab_zeros : ∀ (k u : Nat), u < 2 ^ k →
    eqTab (List.replicate k (zero : R)) u = if u = 0 then one else zero
  | 0, u, h => by
    have : u = 0 := by simp at h; omega
    subst this
    rfl
  | k + 1, u, h => by
    have h' : u / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
    show mul (if u % 2 = 1 then zero else sub one zero) (eqTab (List.replicate k zero) (u / 2)) = _
    rw [eqTab_zeros k (u / 2) h']
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · rw [if_neg (by omega), LawfulCommRing.sub_zero, LawfulCommRing.one_mul]
      by_cases hu : u = 0
      · rw [if_pos (by omega), if_pos hu]
      · rw [if_neg (by omega), if_neg hu]
    · rw [if_pos h1, LawfulCommRing.zero_mul, if_neg (by omega)]

/-- A multilinear extension at the zero point is the entry `0`. -/
theorem mle_zeros (v : Nat → R) (k : Nat) : mle v (List.replicate k zero) = v 0 := by
  rw [← sum_eq_mul_eq_mle, List.length_replicate]
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ k = K + 1 := ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩
  rw [hK, sumTo_succ_left', eqTab_zeros k 0 (by omega), if_pos rfl, LawfulCommRing.one_mul,
    sumTo_eq_zero K (fun u hu => by
      rw [eqTab_zeros k (u + 1) (by omega), if_neg (by omega), LawfulCommRing.zero_mul]),
    LawfulCommRing.add_zero]

/-- **A point padded with zeros reads the smaller cube**: `v~(ρ ‖ 0…0) = v~(ρ)`, the extension of
`v` restricted to the first `2^|ρ|` entries. -/
theorem mle_append_zeros (v : Nat → R) (ρ : List R) (k : Nat) :
    mle v (ρ ++ List.replicate k zero) = mle v ρ := by
  rw [mle_blocks, mle_zeros]
  show mle (fun u => v (0 * 2 ^ ρ.length + u)) ρ = _
  exact mle_congr ρ (fun u _ => by rw [Nat.zero_mul, Nat.zero_add])

/-- **The shift into a region of another lane count** (`AdjacentLinkCo`, `StaticTarget::Shift(s)`
with a source of `2^mB` lanes, the host of `2^|ρ|`): with both points padded with zeros to `n`
bits, `n ≥ |ρ|, mB`, the host's `N~(ρ)`, `N(u)` the source's `A(u + s)` (`0` past its last lane),
is the sum over the source's cube `Σ_{v < 2^mB} S_s~(ρ ‖ 0, v) A(v)`: the degree-2 sum-check the
prover runs over `mB` variables. -/
theorem cross_shift_sum (ρ : List R) (mB n s : Nat) (A : Nat → R) (hm : ρ.length ≤ n) (hB : mB ≤ n) :
    mle (fun u => if u + s < 2 ^ mB then A (u + s) else zero) ρ
      = sumTo (fun v => mul (shiftEval s (ρ ++ List.replicate (n - ρ.length) zero)
          ((bitsOf n v).map bitVal)) (A v)) (2 ^ mB) := by
  have hl : (ρ ++ List.replicate (n - ρ.length) (zero : R)).length = n := by simp; omega
  have hpow : 2 ^ mB ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hB
  have h := shift_sum (ρ ++ List.replicate (n - ρ.length) zero) s (fun v => if v < 2 ^ mB then A v else zero)
  rw [hl] at h
  rw [← mle_append_zeros _ ρ (n - ρ.length),
    mle_congr _ (w := fun u => if u + s < 2 ^ n then (if u + s < 2 ^ mB then A (u + s) else zero) else zero)
      (fun u _ => by
        by_cases h1 : u + s < 2 ^ mB
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1]
          split <;> rfl), h,
    show 2 ^ n = 2 ^ mB + (2 ^ n - 2 ^ mB) by omega, sumTo_split,
    show sumTo (fun l => _) (2 ^ n - 2 ^ mB) = zero from
      sumTo_eq_zero _ (fun l _ => by rw [if_neg (by omega), LawfulCommRing.mul_zero]), LawfulCommRing.add_zero]
  exact sumTo_congr _ (fun v hv => by rw [if_pos hv])

/-- **The last round's shift factor, on the smaller cube**: the extension over the source's `mB`
variables of `v ↦ S_s~(ρ', v)` (`n`-bit `v`) at `ρ₂` is `S_s~(ρ', ρ₂ ‖ 0…0)`, what the verifier
computes (`shift_eval(pad(ρ, n), pad(ρ₂, n), s)`). -/
theorem shiftEval_restrict (ρ' ρ₂ : List R) (s : Nat) (hle : ρ₂.length ≤ ρ'.length) :
    mle (fun v => shiftEval s ρ' ((bitsOf ρ'.length v).map bitVal)) ρ₂
      = shiftEval s ρ' (ρ₂ ++ List.replicate (ρ'.length - ρ₂.length) zero) := by
  unfold shiftEval
  by_cases hs : s < 2 ^ ρ'.length
  · simp only [if_pos hs]
    rw [← mle_shiftTab s false ρ' _ (by simp; omega), mle_append_zeros]
  · simp only [if_neg hs]
    exact mle_const zero ρ₂

end Padded

section PaddedTeeth

/-- **Tooth (instance): a host of two lanes reading lane `u + 1` of a source of four**, at
`ρ = (3)`, `A(v) = v + 1`: both sides of `cross_shift_sum`, computed. -/
theorem tooth_cross_shift_instance :
    mle (fun u => if u + 1 < 2 ^ 2 then ((u + 1 : Nat) : Int) + 1 else 0) ([3] : List Int)
      = sumTo (fun v => mul (shiftEval 1 (([3] : List Int) ++ List.replicate (2 - 1) 0)
          ((bitsOf 2 v).map bitVal)) (((v : Nat) : Int) + 1)) (2 ^ 2) := by
  decide

/-- **Tooth: the sum runs over the source's cube only.** A host of four lanes reading a source of
two: summing over the host's cube with the source's values unpadded (`A = 1` past its last lane)
gives another value. -/
theorem tooth_cross_shift_unpadded :
    mle (fun u => if u + 1 < 2 ^ 1 then (1 : Int) else 0) ([3, 5] : List Int)
      ≠ sumTo (fun v => mul (shiftEval 1 ([3, 5] : List Int) ((bitsOf 2 v).map bitVal)) 1) (2 ^ 2) := by
  decide

end PaddedTeeth

section Teeth

/-- Records `(5), (9)`. -/
def chainRec : Nat → List Nat := fun u => if u = 0 then [5] else [9]

/-- Lane 0's port is enabled and holds `(9)`; lane 1's is disabled. -/
def chainEn : Nat → Nat → Int := fun _ u => if u = 0 then 1 else 0
def chainPort : Nat → Nat → List Nat := fun _ u => if u = 0 then [9] else [0]

/-- **A two-lane chain whose port is the next record has zero defect at every coin.** -/
theorem tooth_chain_holds (τb γ τ μ : List Int) (hτ : τ.length = 1) :
    shiftDefect 1 1 1 chainEn chainPort chainRec τb γ τ μ = zero := by
  refine shift_link_complete 1 1 1 chainEn chainPort chainRec (fun s u hs hu hen => ?_)
    τb γ τ μ hτ
  obtain rfl : s = 0 := by omega
  have hu' : u = 0 ∨ u = 1 := by
    have : (2 : Nat) ^ 1 = 2 := rfl
    omega
  rcases hu' with rfl | rfl
  · decide
  · exact absurd rfl hen

/-- The second row disagrees with the first row's port: record `(8)`, port `(9)`. -/
def brokenRec : Nat → List Nat := fun u => if u = 0 then [5] else [8]

/-- **The broken chain has a nonzero defect** at `τ_b = 0` (bit 0 of each word), `γ = μ = 1`,
`τ = 0` (lane 0). -/
theorem tooth_chain_breaks :
    shiftDefect 1 1 1 chainEn chainPort brokenRec [0, 0, 0, 0, 0, 0] [1] [0] [1] ≠ (zero : Int) := by
  decide

/-- Lane 1, the last lane, has an enabled port holding `(1)`. -/
def lastEn : Nat → Nat → Int := fun _ u => if u = 1 then 1 else 0
def lastPort : Nat → Nat → List Nat := fun _ u => if u = 1 then [1] else [0]

/-- **An enabled port at the last lane has a nonzero defect** (at `τ = 1`, lane 1). -/
theorem tooth_last_enabled :
    shiftDefect 1 1 1 lastEn lastPort chainRec [0, 0, 0, 0, 0, 0] [1] [1] [1] ≠ (zero : Int) := by
  decide

/-- Both ports enabled; the last lane's port holds the zero tuple. -/
def zeroEn : Nat → Nat → Int := fun _ _ => 1
def zeroPort : Nat → Nat → List Nat := fun _ u => if u = 0 then [9] else [0]

/-- **An enabled port at the last lane holding the zero tuple is accepted**: the defect is zero
at every coin. Refusing an enabled call at the last lane rests on the record holding a nonzero
word (the zkVM's `en = !0`). -/
theorem tooth_last_zero_tuple (τb γ τ μ : List Int) (hτ : τ.length = 1) :
    shiftDefect 1 1 1 zeroEn zeroPort chainRec τb γ τ μ = zero := by
  refine shift_link_complete 1 1 1 zeroEn zeroPort chainRec (fun s u hs hu _ => ?_) τb γ τ μ hτ
  obtain rfl : s = 0 := by omega
  have hu' : u = 0 ∨ u = 1 := by
    have : (2 : Nat) ^ 1 = 2 := rfl
    omega
  rcases hu' with rfl | rfl <;> decide

/-- A hash host and a companion whose entries are swapped: row 0's instance is row 1's. -/
def hashHost : Nat → Nat := fun u => if u = 0 then 1 else 0
def hashComp : Nat → Nat := fun u => hashHost (1 - u)

/-- **The swapped companion is caught**: at `τ_b = 0`, `ρ = 0` the two values differ. -/
theorem tooth_aligned_swapped :
    alignedVal ([0, 0, 0, 0, 0, 0] : List Int) [0] hashHost
      ≠ alignedVal ([0, 0, 0, 0, 0, 0] : List Int) [0] hashComp := by
  decide

/-- **Tooth (satisfiable instance): two blocks of two entries.** The table `[1, 2, 3, 4]` at
`(r_lo, r_hi) = (5, 7)` is block `[1, 2]` and block `[3, 4]` at `5`, combined at `7`. -/
theorem tooth_mle_blocks_instance :
    mle (fun i => ((i : Int) + 1)) [5, 7] = mle (fun k => mle (fun u => ((k * 2 + u : Nat) : Int) + 1) [5]) [7] := by
  decide

/-- **Tooth: the offset is load-bearing.** Reading block `k` at offset `k` instead of `k * 2` gives
another value on the same table. -/
theorem tooth_mle_blocks_offset :
    mle (fun i => ((i : Int) + 1)) [5, 7] ≠ mle (fun k => mle (fun u => ((k + u : Nat) : Int) + 1) [5]) [7] := by
  decide

/-- **Tooth (satisfiable instance): `3 + 3 = 6` on three bits**, and the automaton says so. -/
theorem tooth_shift_holds : shiftW 3 ((bitsOf 3 3).map bitVal : List Int) ((bitsOf 3 6).map bitVal) false = 1 := by
  decide

/-- **Tooth: another stride is refused**: `6` is not `3 + 2`. -/
theorem tooth_shift_other_stride : shiftW 2 ((bitsOf 3 3).map bitVal : List Int) ((bitsOf 3 6).map bitVal) false = 0 := by
  decide

/-- **Tooth: no wrap**: `6 + 3 = 9` does not fit three bits, so `y = 1` is not reached. -/
theorem tooth_shift_no_wrap : shiftW 3 ((bitsOf 3 6).map bitVal : List Int) ((bitsOf 3 1).map bitVal) false = 0 := by
  decide

/-- A target of one row, record `(7)`; both lanes of the host read row `0`. -/
def rowRec : Nat → List Nat := fun _ => [7]
def rowEn : Nat → Nat → Int := fun _ _ => 1
def rowPort : Nat → Nat → List Nat := fun _ _ => [7]
def rowPortBad : Nat → Nat → List Nat := fun _ u => if u = 1 then [6] else [7]

/-- **A broadcast holds**: every lane holds row `0`'s record, at every coin. -/
theorem tooth_row_holds (τb γ τ μ : List Int) (hτ : τ.length = 1) :
    staticDefect 1 1 1 rowEn rowPort (fun _ => 0) rowRec τb γ τ μ = zero :=
  static_link_complete 1 1 1 rowEn rowPort (fun _ => 0) rowRec (fun _ _ _ _ _ => rfl) τb γ τ μ hτ

/-- **A consumer that holds another value has a nonzero defect** (at `τ = 1`, lane 1). -/
theorem tooth_row_breaks :
    staticDefect 1 1 1 rowEn rowPortBad (fun _ => 0) rowRec [0, 0, 0, 0, 0, 0] [1] [1] [1] ≠ (zero : Int) := by
  decide

/-- An instance of `mle_shiftTab` off the cube (`s = 3`, `ρ = (2, 5)`, `y = (3, 4)`), computed. -/
theorem tooth_shiftTab_point :
    mle (fun v => shiftW 3 ([2, 5] : List Int) ((bitsOf 2 v).map bitVal) false) [3, 4]
      = shiftW 3 ([2, 5] : List Int) [3, 4] false := by
  decide

/-- **One chain of two lanes has zero chain defect at every coin**: both lanes active, lane 0's
port enabled and holding lane 1's record (`tooth_chain_holds`' table). -/
theorem tooth_one_chain_holds (τb γ τ μ : List Int) (hτ : τ.length = 1) :
    chainDefect 1 1 1 chainEn chainPort chainRec (fun _ => 1) (chainEn 0) τb γ τ μ = zero := by
  refine chain_link_complete 1 1 1 chainEn chainPort chainRec (fun _ => 1) (chainEn 0)
    (fun s u hs hu hen => ?_) (fun u hu _ => ?_) τb γ τ μ hτ
  · obtain rfl : s = 0 := by omega
    have hu' : u = 0 ∨ u = 1 := by
      have : (2 : Nat) ^ 1 = 2 := rfl
      omega
    rcases hu' with rfl | rfl
    · decide
    · exact absurd rfl hen
  · obtain rfl : u = 0 := by
      have : (2 : Nat) ^ 1 = 2 := rfl
      omega
    decide

/-- Two active lanes and no port enabled: two chains of one lane each. -/
def twoEn : Nat → Nat → Int := fun _ _ => 0

/-- The link without the chain term accepts the two chains: no port is enabled, so the shift
defect is zero at every coin. -/
theorem tooth_second_chain_passes_the_link (τb γ τ μ : List Int) (hτ : τ.length = 1) :
    shiftDefect 1 1 1 twoEn chainPort chainRec τb γ τ μ = zero :=
  shift_link_complete 1 1 1 twoEn chainPort chainRec (fun _ _ _ _ hen => absurd rfl hen) τb γ τ μ hτ

/-- **The second chain has a nonzero chain defect** at `τ = 0` (lane 0, whose next lane is active
and which calls nothing) with the chain weight `1`. -/
theorem tooth_second_chain_breaks :
    chainDefect 1 1 1 twoEn chainPort chainRec (fun _ => 1) (twoEn 0) [0, 0, 0, 0, 0, 0] [1] [0] [1, 1]
      ≠ (zero : Int) := by
  decide

end Teeth

#assert_std_axioms chainDefect_eq chain_link_rejects chain_link_complete tooth_one_chain_holds
  tooth_second_chain_passes_the_link tooth_second_chain_breaks
#assert_std_axioms shift_link_rejects shift_link_rejects_next shift_link_rejects_last
  shift_link_complete static_link_rejects row_link_rejects cross_shift_link_rejects static_link_complete
  staticDefect_cube static_check_sound
#assert_std_axioms succEval_cons succEval_bits succEval_bits_snd succ_sum mle_succTab
#assert_std_axioms aligned_link_rejects aligned_link_sound
#assert_std_axioms tooth_chain_holds tooth_chain_breaks tooth_last_enabled tooth_last_zero_tuple
  tooth_aligned_swapped
#assert_std_axioms foldAll_append foldAll_shift mle_blocks tooth_mle_blocks_instance tooth_mle_blocks_offset
#assert_std_axioms shiftSummand_compress shiftW_bits shiftW_bits_one tooth_shift_holds tooth_shift_other_stride
  tooth_shift_no_wrap
#assert_std_axioms fold_eqBit mle_shiftTab tooth_row_holds tooth_row_breaks tooth_shiftTab_point
#assert_std_axioms shiftW_bits_snd shift_sum eqTab_zeros mle_zeros mle_append_zeros cross_shift_sum
  shiftEval_restrict tooth_cross_shift_instance tooth_cross_shift_unpadded

/-! ## 6. Ports as rows for `AdjacentLinkCo` (including the char-2 single-chain check)

A host of `P` ports (`pv = ⌈log2 P⌉` port variables, `P ≤ 2^pv`) and `2^m` lanes is checked as a
virtual table of `2^(pv + m)` rows `x = p + 2^pv · u`:
* `adjRowsShiftDefect`: the shift defect over rows `(p, u)` with row coin `τ = τ_π ++ τ_u`.
* `adjRowsChainRow`: `nextTab m act u · (δ_0(p) - en(p, u))` (in characteristic 2,
  `E(u) · (δ_0(p) + en(p, u))`), whose sum against `eq(τ_u, u)` over all `2^(pv + m)` rows is
  `mle (chainTerm m act (rowEnSum P en)) τ_u` (`adjRowsChain_cube_eq`).
* `adjacent_ports_as_rows_rejects`: if either an enabled port `p₀ < P` of lane `u₀ < 2^m` holds a
  tuple different from `nextRec m C rec (u₀ + 1)`, OR an active lane `u₀ + 1 < 2^m` follows a lane
  with `rowEnSum P en u₀ ≠ 1`, then `adjRowsDefect` vanishes on at most
  `((6 + C) + (pv + m) + 1) / |S|` of the coins `(τ_b, γ, τ_π, τ_u, μ_c)`.
* `adjacent_ports_as_rows_complete`: completeness for honest single-chain multi-port tables.
* Teeth (over `Int` and `GF(2)`): `tooth_adj_rows_honest`, `tooth_adj_rows_bad_port`,
  `tooth_adj_rows_second_chain`, and `tooth_adj_rows_char2_two_ports_breaks` (over `GF(2)`, two
  enabled ports in lane 0 satisfy `1 + 1 = 0 ≠ 1`, passing the shift defect while caught by the
  chain defect). -/

section AdjacentPortsAsRows

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- Sum of port enables in lane `u`: `e(u) = Σ_{p < P} en(p, u)`. -/
def rowEnSum (P : Nat) (en : Nat → Nat → R) (u : Nat) : R :=
  sumTo (fun p => en p u) P

/-- The shift defect over `(port, lane)` rows `x = p + 2^pv · u` with row coin `τ = τ_π ++ τ_u`. -/
def adjRowsShiftDefect (pv _m P _C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (σ : Nat → Nat) (entry : Nat → List Nat) (τb γ τ : List R) : R :=
  mle (fun x => mul (portRows pv P en x)
    (portDefect τb γ (entry (σ (x / 2 ^ pv))) (port (x % 2 ^ pv) (x / 2 ^ pv)))) τ

/-- Row-level single-chain summand `E(u) · (δ_0(p) - en(p, u))` (`E(u) · (δ_0(p) + en(p, u))` in
characteristic 2). -/
def adjRowsChainRow (pv m P : Nat) (en : Nat → Nat → R) (act : Nat → R) (x : Nat) : R :=
  mul (nextTab m act (x / 2 ^ pv)) (sub (ind 0 (x % 2 ^ pv)) (portRows pv P en x))

/-- Combined `(port, lane)` adjacent + single-chain defect with row coin `τ = τ_π ++ τ_u` and
chain mixing coin `μ_c`. -/
def adjRowsDefect (pv m P C : Nat) (en : Nat → Nat → R) (port : Nat → Nat → List Nat)
    (rec : Nat → List Nat) (act : Nat → R) (τb γ τ : List R) (μc : R) : R :=
  add (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec) τb γ τ)
    (mul μc (mle (chainTerm m act (rowEnSum P en)) (τ.drop pv)))

theorem sumTo_prod_block (f : Nat → R) (A : Nat) : ∀ B,
    sumTo f (A * B) = sumTo (fun u => sumTo (fun p => f (p + A * u)) A) B
  | 0 => by simp [sumTo]
  | B + 1 => by
    rw [Nat.mul_succ, sumTo_split, sumTo_prod_block f A B]
    show add _ (sumTo (fun l => f (A * B + l)) A) = add _ (sumTo (fun p => f (p + A * B)) A)
    congr 1
    exact sumTo_congr A (fun p _ => by rw [Nat.add_comm])

omit [DecidableEq R] in
theorem sumTo_ind_zero (N : Nat) (hN : 0 < N) : sumTo (fun p => (ind 0 p : R)) N = one := by
  have h := sum_ind_mul (fun _ => (one : R)) 0 N hN
  rw [show (fun i => mul (ind 0 i) (one : R)) = (fun p => (ind 0 p : R)) from
    funext fun p => mul_one _] at h
  exact h

/-- **Row-cube identity for the single-chain term**: summing `eq(τ_u, u) · E(u) · (δ_0(p) - en(p, u))`
over all `2^(pv + m)` rows `(p, u)` yields `mle (chainTerm m act (rowEnSum P en)) τ_u`. -/
theorem adjRowsChain_cube_eq (pv m P : Nat) (hP : P ≤ 2 ^ pv) (en : Nat → Nat → R)
    (act : Nat → R) (τu : List R) (hτu : τu.length = m) :
    sumTo (fun x => mul (eqTab τu (x / 2 ^ pv)) (adjRowsChainRow pv m P en act x)) (2 ^ (pv + m))
      = mle (chainTerm m act (rowEnSum P en)) τu := by
  rw [Nat.pow_add, sumTo_prod_block, ← sum_eq_mul_eq_mle, hτu]
  refine sumTo_congr (2 ^ m) fun u _ => ?_
  have hpos : 0 < 2 ^ pv := Nat.two_pow_pos pv
  have hin : sumTo (fun p => mul (eqTab τu ((p + 2 ^ pv * u) / 2 ^ pv))
      (adjRowsChainRow pv m P en act (p + 2 ^ pv * u))) (2 ^ pv)
      = mul (mul (eqTab τu u) (nextTab m act u))
          (sub (sumTo (fun p => (ind 0 p : R)) (2 ^ pv))
            (sumTo (fun p => if p < P then en p u else zero) (2 ^ pv))) := by
    rw [← sumTo_sub', ← pl_sumTo_mul_left]
    refine sumTo_congr (2 ^ pv) fun p hp => ?_
    have hmod : (p + 2 ^ pv * u) % 2 ^ pv = p := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    have hdiv : (p + 2 ^ pv * u) / 2 ^ pv = u := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp, Nat.zero_add]
    unfold adjRowsChainRow portRows
    rw [hmod, hdiv, mul_assoc]
  rw [hin, sumTo_ind_zero (2 ^ pv) hpos]
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ pv = P + c := ⟨2 ^ pv - P, by omega⟩
  rw [hc, sumTo_trunc (fun p => en p u) P c, mul_assoc]
  rfl

omit [DecidableEq R] in
/-- In characteristic 2, `sub` is `add`, so `adjRowsChainRow` is `E(u) · (δ_0(p) + en(p, u))`. -/
theorem adjRowsChainRow_char2 (h2 : Char2 R) (pv m P : Nat) (en : Nat → Nat → R)
    (act : Nat → R) (x : Nat) :
    adjRowsChainRow pv m P en act x
      = mul (nextTab m act (x / 2 ^ pv)) (add (ind 0 (x % 2 ^ pv)) (portRows pv P en x)) := by
  have hneg : ∀ y : R, neg y = y := fun y => by
    have h2y : add y y = zero := by
      calc add y y = add (mul one y) (mul one y) := by rw [one_mul]
        _ = mul (add one one) y := (LawfulCommRing.right_distrib one one y).symm
        _ = mul zero y := by rw [h2]
        _ = zero := LawfulCommRing.zero_mul y
    calc neg y = add (neg y) zero := (add_zero _).symm
      _ = add (neg y) (add y y) := by rw [h2y]
      _ = add (add (neg y) y) y := (add_assoc _ _ _).symm
      _ = add (add y (neg y)) y := by rw [add_comm (neg y) y]
      _ = add zero y := by rw [← sub_eq_add_neg, LawfulCommRing.sub_self]
      _ = y := zero_add y
  unfold adjRowsChainRow
  rw [sub_eq_add_neg, hneg]

theorem filter_nodup_at_most_one {α : Type} (l : List α) (hl : l.Nodup) (P : α → Bool)
    (huniq : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → a = b) :
    (l.filter P).length ≤ 1 := by
  have hnd : (l.filter P).Nodup := hl.filter P
  cases h : l.filter P with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      exfalso
      have ha : a ∈ l.filter P := by rw [h]; simp
      have hb : b ∈ l.filter P := by rw [h]; simp
      rw [List.mem_filter] at ha hb
      have heq : a = b := huniq a b ha.1 hb.1 ha.2 hb.2
      rw [h, List.nodup_cons] at hnd
      exact hnd.1 (by simp [heq])

/-- Over a duplicate-free list `S`, an affine equation `A + μ · B = 0` with `A ≠ 0 ∨ B ≠ 0` has
at most one root `μ ∈ S`. -/
theorem affine_zero_count (S : List R) (hS : S.Nodup) (A B : R) (hne : A ≠ zero ∨ B ≠ zero) :
    ((tuples S 1).filter (fun s => decide (add A (mul (s.headD zero) B) = zero))).length * S.length
      ≤ 1 * S.length ^ 1 := by
  have hmap : ∀ l : List R, l.flatMap (fun r => [[r]]) = l.map (fun x => [x]) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have ht1 : tuples S 1 = S.map (fun x => [x]) := by
    unfold tuples tuples
    simpa [List.map] using hmap S
  rw [ht1, List.filter_map, List.length_map, Nat.pow_one]
  have hle : (S.filter (fun x => decide (add A (mul x B) = zero))).length ≤ 1 := by
    refine filter_nodup_at_most_one S hS _ fun a b _ _ ha hb => ?_
    have ha' : add A (mul a B) = zero := of_decide_eq_true ha
    have hb' : add A (mul b B) = zero := of_decide_eq_true hb
    by_cases hB : B = zero
    · rw [hB, LawfulCommRing.mul_zero, add_zero] at ha'
      exact absurd ha' (hne.resolve_right (fun h => h hB))
    · have hsub : mul (sub a b) B = zero := by
        rw [LawfulCommRing.sub_mul]
        have h1 : sub (add A (mul a B)) (add A (mul b B)) = zero := by
          rw [ha', hb', LawfulCommRing.sub_self]
        rw [← h1]
        have hcancel : add A (neg A) = zero := by rw [← sub_eq_add_neg, LawfulCommRing.sub_self]
        calc sub (mul a B) (mul b B)
            = add zero (add (mul a B) (neg (mul b B))) := by rw [zero_add, sub_eq_add_neg]
          _ = add (add A (neg A)) (add (mul a B) (neg (mul b B))) := by rw [hcancel]
          _ = add (add A (mul a B)) (add (neg A) (neg (mul b B))) := by
              rw [add_assoc A (neg A), ← add_assoc (neg A) (mul a B), add_comm (neg A) (mul a B),
                add_assoc (mul a B) (neg A), ← add_assoc A (mul a B)]
          _ = sub (add A (mul a B)) (add A (mul b B)) := by rw [sub_eq_add_neg, neg_add]
      rcases LawfulIntegralDomain.mul_eq_zero _ _ hsub with h0 | h0
      · exact eq_of_sub_eq_zero h0
      · exact absurd h0 hB
  exact Nat.mul_le_mul_right S.length hle

/-- **Port misread under ports-as-rows**: if an enabled port `p₀ < P` of lane `u₀ < 2^m` holds a
tuple different from `nextRec m C rec (u₀ + 1)`, the combined defect `adjRowsDefect` vanishes on
at most `((6 + C) + (pv + m) + 1) / |S|` of the coins `(τ_b, γ, τ_π, τ_u, μ_c)`. -/
theorem adjacent_ports_as_rows_port_rejects (S : List R) (hS : S.Nodup) (pv m P C : Nat)
    (hP : P ≤ 2 ^ pv) (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (rec : Nat → List Nat)
    (act : Nat → R) (p₀ u₀ : Nat) (hp : p₀ < P) (hu : u₀ < 2 ^ m) (hen : en p₀ u₀ ≠ zero)
    (hlp : (port p₀ u₀).length = C)
    (hlr : u₀ + 1 < 2 ^ m → (rec (u₀ + 1)).length = C)
    (hwp : ∀ x ∈ port p₀ u₀, x < 2 ^ 64)
    (hwr : u₀ + 1 < 2 ^ m → ∀ x ∈ rec (u₀ + 1), x < 2 ^ 64)
    (hbad : nextRec m C rec (u₀ + 1) ≠ port p₀ u₀) :
    ((tuples S (((6 + C) + (pv + m)) + 1)).filter (fun z => decide
        (adjRowsDefect pv m P C en port rec act
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6)
          ((z.take ((6 + C) + (pv + m))).drop (6 + C))
          ((z.drop ((6 + C) + (pv + m))).headD zero) = zero))).length * S.length
      ≤ (((6 + C) + (pv + m)) + 1) * S.length ^ (((6 + C) + (pv + m)) + 1) := by
  have hle : (nextRec m C rec (u₀ + 1)).length = C := by
    unfold nextRec; split; exact hlr ‹_›; simp
  have hwe : ∀ x ∈ nextRec m C rec (u₀ + 1), x < 2 ^ 64 := by
    unfold nextRec
    split
    · exact hwr ‹_›
    · intro x hx; rw [List.eq_of_mem_replicate hx]; decide
  have hp' : p₀ < 2 ^ pv := Nat.lt_of_lt_of_le hp hP
  have hx0 : p₀ + 2 ^ pv * u₀ < 2 ^ (pv + m) := by
    rw [Nat.pow_add]
    calc p₀ + 2 ^ pv * u₀ < 2 ^ pv + 2 ^ pv * u₀ := by omega
      _ = 2 ^ pv * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ pv * 2 ^ m := Nat.mul_le_mul_left _ hu
  have hmod : (p₀ + 2 ^ pv * u₀) % 2 ^ pv = p₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']
  have hdiv : (p₀ + 2 ^ pv * u₀) / 2 ^ pv = u₀ := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos pv), Nat.div_eq_of_lt hp', Nat.zero_add]
  have hpd := port_defect_rejects S hS (nextRec m C rec (u₀ + 1)) (port p₀ u₀) (by rw [hle, hlp])
    hwe hwp hbad
  rw [hlp] at hpd
  have hshift : ((tuples S ((6 + C) + (pv + m))).filter (fun y => decide
        (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
          ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)) = zero))).length
        * S.length
      ≤ ((6 + C) + (pv + m)) * S.length ^ ((6 + C) + (pv + m)) := by
    refine count_compose S (6 + C) (pv + m) (6 + C) (pv + m)
      (fun a => decide (portDefect (a.take 6) (a.drop 6) (nextRec m C rec (u₀ + 1)) (port p₀ u₀) = zero))
      _ hpd (fun a ha hAa => ?_)
    have hla := tuples_length S (6 + C) a ha
    have hpd_ne : portDefect (a.take 6) (a.drop 6) (nextRec m C rec (u₀ + 1)) (port p₀ u₀) ≠ zero := by
      intro h0; rw [decide_eq_true h0] at hAa; exact absurd hAa (by decide)
    have hcg : (tuples S (pv + m)).filter (fun τ => decide
          (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
            (((a ++ τ).take (6 + C)).take 6) (((a ++ τ).take (6 + C)).drop 6)
            ((a ++ τ).drop (6 + C)) = zero))
        = (tuples S (pv + m)).filter (fun τ => decide
          (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
            (a.take 6) (a.drop 6) τ = zero)) := by
      apply List.filter_congr
      intro τ _
      rw [← hla, List.take_left, List.drop_left]
    rw [hcg]
    refine mle_zero_count S hS _ (pv + m) ⟨p₀ + 2 ^ pv * u₀, hx0, ?_⟩
    rw [portRows_at pv P en p₀ u₀ hp hP, hmod, hdiv]
    exact LawfulIntegralDomain.mul_ne_zero hen hpd_ne
  refine count_compose S ((6 + C) + (pv + m)) 1 ((6 + C) + (pv + m)) 1
    (fun y => decide (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
      ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)) = zero))
    _ hshift (fun y hy hAy => ?_)
  have hly := tuples_length S _ y hy
  have hsh_ne : adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
      ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)) ≠ zero := by
    intro h0; rw [decide_eq_true h0] at hAy; exact absurd hAy (by decide)
  have hcg : (tuples S 1).filter (fun s => decide
        (adjRowsDefect pv m P C en port rec act
          ((((y ++ s).take ((6 + C) + (pv + m))).take (6 + C)).take 6)
          ((((y ++ s).take ((6 + C) + (pv + m))).take (6 + C)).drop 6)
          (((y ++ s).take ((6 + C) + (pv + m))).drop (6 + C))
          (((y ++ s).drop ((6 + C) + (pv + m))).headD zero) = zero))
      = (tuples S 1).filter (fun s => decide
        (add (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
            ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)))
          (mul (s.headD zero) (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv)))
          = zero)) := by
    apply List.filter_congr
    intro s _
    rw [← hly, List.take_left, List.drop_left]
    rfl
  rw [hcg]
  exact affine_zero_count S hS _ _ (Or.inl hsh_ne)

/-- **Broken single-chain under ports-as-rows**: if lane `u₀ + 1 < 2^m` is active (`act (u₀ + 1) ≠ 0`)
and lane `u₀`'s port enables do not sum to `1` (`rowEnSum P en u₀ ≠ 1` — e.g. zero ports enabled or
two ports enabled in characteristic 2), then `adjRowsDefect` vanishes on at most `(m + 1) / |S|` of
the coins `(τ_b, γ, τ_π, τ_u, μ_c)`. -/
theorem adjacent_ports_as_rows_chain_rejects (S : List R) (hS : S.Nodup) (pv m P C : Nat)
    (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (act : Nat → R)
    (u₀ : Nat) (hu : u₀ + 1 < 2 ^ m) (hact : act (u₀ + 1) ≠ zero) (he : rowEnSum P en u₀ ≠ one) :
    ((tuples S (((6 + C) + (pv + m)) + 1)).filter (fun z => decide
        (adjRowsDefect pv m P C en port rec act
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6)
          ((z.take ((6 + C) + (pv + m))).drop (6 + C))
          ((z.drop ((6 + C) + (pv + m))).headD zero) = zero))).length * S.length
      ≤ (m + 1) * S.length ^ (((6 + C) + (pv + m)) + 1) := by
  have hterm : chainTerm m act (rowEnSum P en) u₀ ≠ zero := by
    unfold chainTerm nextTab
    rw [ite_eq_left hu]
    exact LawfulIntegralDomain.mul_ne_zero hact (fun h => he (eq_of_sub_eq_zero h).symm)
  have hchain_y : ((tuples S ((6 + C) + (pv + m))).filter (fun y => decide
        (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) = zero))).length * S.length
      ≤ m * S.length ^ ((6 + C) + (pv + m)) := by
    have hstep1 : ∀ a, a ∈ tuples S (6 + C) →
        ((tuples S (pv + m)).filter (fun τ => decide
            (mle (chainTerm m act (rowEnSum P en)) (((a ++ τ).drop (6 + C)).drop pv) = zero))).length
          * S.length
        ≤ m * S.length ^ (pv + m) := by
      intro a ha
      have hla := tuples_length S (6 + C) a ha
      have hcg1 : (tuples S (pv + m)).filter (fun τ => decide
            (mle (chainTerm m act (rowEnSum P en)) (((a ++ τ).drop (6 + C)).drop pv) = zero))
          = (tuples S (pv + m)).filter (fun τ => decide
            (mle (chainTerm m act (rowEnSum P en)) (τ.drop pv) = zero)) := by
        apply List.filter_congr; intro τ _; rw [← hla, List.drop_left]
      rw [hcg1]
      have hsub := count_compose S pv m 0 m (fun _ => false)
        (fun τ => decide (mle (chainTerm m act (rowEnSum P en)) (τ.drop pv) = zero))
        (by
          have hf : (tuples S pv).filter (fun _ => false) = [] := by
            induction tuples S pv with
            | nil => rfl
            | cons _ _ ih => simp [List.filter, ih]
          simp [hf])
        (fun τπ hπ _ => by
          have hlπ := tuples_length S pv τπ hπ
          have hcg2 : (tuples S m).filter (fun τu => decide
                (mle (chainTerm m act (rowEnSum P en)) ((τπ ++ τu).drop pv) = zero))
              = (tuples S m).filter (fun τu => decide
                (mle (chainTerm m act (rowEnSum P en)) τu = zero)) := by
            apply List.filter_congr; intro τu _; rw [← hlπ, List.drop_left]
          rw [hcg2]
          exact mle_zero_count S hS (chainTerm m act (rowEnSum P en)) m ⟨u₀, by omega, hterm⟩)
      simpa using hsub
    have hfull := count_compose S (6 + C) (pv + m) 0 m (fun _ => false)
      (fun y => decide (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) = zero))
      (by
        have hf : (tuples S (6 + C)).filter (fun _ => false) = [] := by
          induction tuples S (6 + C) with
          | nil => rfl
          | cons _ _ ih => simp [List.filter, ih]
        simp [hf])
      (fun a ha _ => hstep1 a ha)
    simpa using hfull
  refine count_compose S ((6 + C) + (pv + m)) 1 m 1
    (fun y => decide (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) = zero))
    _ hchain_y (fun y hy hAy => ?_)
  have hly := tuples_length S _ y hy
  have hch_ne : mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) ≠ zero := by
    intro h0; rw [decide_eq_true h0] at hAy; exact absurd hAy (by decide)
  have hcg : (tuples S 1).filter (fun s => decide
        (adjRowsDefect pv m P C en port rec act
          ((((y ++ s).take ((6 + C) + (pv + m))).take (6 + C)).take 6)
          ((((y ++ s).take ((6 + C) + (pv + m))).take (6 + C)).drop 6)
          (((y ++ s).take ((6 + C) + (pv + m))).drop (6 + C))
          (((y ++ s).drop ((6 + C) + (pv + m))).headD zero) = zero))
      = (tuples S 1).filter (fun s => decide
        (add (adjRowsShiftDefect pv m P C en port (· + 1) (nextRec m C rec)
            ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)))
          (mul (s.headD zero) (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv)))
          = zero)) := by
    apply List.filter_congr
    intro s _
    rw [← hly, List.take_left, List.drop_left]
    rfl
  rw [hcg]
  exact affine_zero_count S hS _ _ (Or.inr hch_ne)

/-- **Unified ports-as-rows soundness theorem for `AdjacentLinkCo`.**
If either (a) some enabled port `p₀ < P` of lane `u₀ < 2^m` disagrees with `nextRec m C rec (u₀ + 1)`,
or (b) some active lane `u₀ + 1 < 2^m` follows a lane whose port enables do not sum to `1`
(including `0` ports enabled or `2` ports enabled in characteristic 2), then the combined
`(port, lane)` defect `adjRowsDefect` vanishes on at most `((6 + C) + (pv + m) + 1) / |S|` of the
coins `(τ_b, γ, τ_π, τ_u, μ_c)`. -/
theorem adjacent_ports_as_rows_rejects (S : List R) (hS : S.Nodup) (pv m P C : Nat)
    (hP : P ≤ 2 ^ pv) (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (rec : Nat → List Nat)
    (act : Nat → R)
    (hbad :
      (∃ p₀ u₀, p₀ < P ∧ u₀ < 2 ^ m ∧ en p₀ u₀ ≠ zero ∧ (port p₀ u₀).length = C
        ∧ (u₀ + 1 < 2 ^ m → (rec (u₀ + 1)).length = C)
        ∧ (∀ x ∈ port p₀ u₀, x < 2 ^ 64)
        ∧ (u₀ + 1 < 2 ^ m → ∀ x ∈ rec (u₀ + 1), x < 2 ^ 64)
        ∧ nextRec m C rec (u₀ + 1) ≠ port p₀ u₀)
      ∨ (∃ u₀, u₀ + 1 < 2 ^ m ∧ act (u₀ + 1) ≠ zero ∧ rowEnSum P en u₀ ≠ one)) :
    ((tuples S (((6 + C) + (pv + m)) + 1)).filter (fun z => decide
        (adjRowsDefect pv m P C en port rec act
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
          (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6)
          ((z.take ((6 + C) + (pv + m))).drop (6 + C))
          ((z.drop ((6 + C) + (pv + m))).headD zero) = zero))).length * S.length
      ≤ (((6 + C) + (pv + m)) + 1) * S.length ^ (((6 + C) + (pv + m)) + 1) := by
  rcases hbad with ⟨p₀, u₀, hp, hu, hen, hlp, hlr, hwp, hwr, hne⟩ | ⟨u₀, hu, hact, he⟩
  · exact adjacent_ports_as_rows_port_rejects S hS pv m P C hP en port rec act p₀ u₀ hp hu hen
      hlp hlr hwp hwr hne
  · refine Nat.le_trans
      (adjacent_ports_as_rows_chain_rejects S hS pv m P C en port rec act u₀ hu hact he) ?_
    exact Nat.mul_le_mul_right _ (by omega)

omit [DecidableEq R] in
/-- **Completeness of ports-as-rows `AdjacentLinkCo`.** If every enabled port `p < P` in lane
`u < 2^m` holds `nextRec m C rec (u + 1)` and every active lane `u + 1 < 2^m` follows a lane with
`rowEnSum P en u = 1`, then `adjRowsDefect = 0` at every coin `(τ_b, γ, τ, μ_c)`. -/
theorem adjacent_ports_as_rows_complete (pv m P C : Nat) (_hP : P ≤ 2 ^ pv) (en : Nat → Nat → R)
    (port : Nat → Nat → List Nat) (rec : Nat → List Nat) (act : Nat → R)
    (hok : ∀ p u, p < P → u < 2 ^ m → en p u ≠ zero → port p u = nextRec m C rec (u + 1))
    (hchain : ∀ u, u + 1 < 2 ^ m → act (u + 1) ≠ zero → rowEnSum P en u = one)
    (τb γ τ : List R) (hτ : τ.length = pv + m) (μc : R) :
    adjRowsDefect pv m P C en port rec act τb γ τ μc = zero := by
  unfold adjRowsDefect adjRowsShiftDefect
  have hsh : mle (fun x => mul (portRows pv P en x)
      (portDefect τb γ (nextRec m C rec (x / 2 ^ pv + 1)) (port (x % 2 ^ pv) (x / 2 ^ pv)))) τ
      = zero := by
    rw [mle_congr τ (w := fun _ => (zero : R)) ?_, mle_const]
    intro x hx
    rw [hτ, Nat.pow_add] at hx
    have hdiv : x / 2 ^ pv < 2 ^ m := Nat.div_lt_of_lt_mul hx
    unfold portRows
    by_cases hp : x % 2 ^ pv < P
    · rw [ite_eq_left hp]
      by_cases he : en (x % 2 ^ pv) (x / 2 ^ pv) = zero
      · rw [he, LawfulCommRing.zero_mul]
      · rw [hok _ _ hp hdiv he]
        unfold portDefect
        rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
    · rw [ite_eq_right hp, LawfulCommRing.zero_mul]
  have hch : mle (chainTerm m act (rowEnSum P en)) (τ.drop pv) = zero := by
    rw [mle_congr (τ.drop pv) (w := fun _ => (zero : R)) ?_, mle_const]
    intro u _
    unfold chainTerm nextTab
    by_cases h : u + 1 < 2 ^ m
    · rw [ite_eq_left h]
      by_cases ha : act (u + 1) = zero
      · rw [ha, LawfulCommRing.zero_mul]
      · rw [hchain u h ha, LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
    · rw [ite_eq_right h, LawfulCommRing.zero_mul]
  rw [hsh, hch, LawfulCommRing.mul_zero, add_zero]

end AdjacentPortsAsRows

section AdjacentPortsAsRowsTeeth

/-- Three ports (`P = 3, pv = 2`), two lanes (`m = 1`): port 2 enabled in lane 0 holding `[9]`
matching lane 1's record `[9]`. -/
def rowsPort3En : Nat → Nat → Int := fun p u => if p = 2 ∧ u = 0 then 1 else 0
def rowsPort3Val : Nat → Nat → List Nat := fun p u => if p = 2 ∧ u = 0 then [9] else [0]
def rowsPort3Bad : Nat → Nat → List Nat := fun p u => if p = 2 ∧ u = 0 then [8] else [0]

/-- **Honest multi-port tooth:** 3 ports in 4 port slots (`pv = 2`), port 2 enabled in lane 0 ->
zero `adjRowsDefect` at every coin. -/
theorem tooth_adj_rows_honest (τb γ τ : List Int) (hτ : τ.length = 2 + 1) (μc : Int) :
    adjRowsDefect 2 1 3 1 rowsPort3En rowsPort3Val chainRec (fun _ => 1) τb γ τ μc = zero := by
  refine adjacent_ports_as_rows_complete 2 1 3 1 (by decide) rowsPort3En rowsPort3Val chainRec
    (fun _ => 1) (fun p u hp hu hen => ?_) (fun u hu _ => ?_) τb γ τ hτ μc
  · have hu' : u = 0 ∨ u = 1 := by have : (2 : Nat) ^ 1 = 2 := rfl; omega
    have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hp' with rfl | rfl | rfl <;> rcases hu' with rfl | rfl
    · exact absurd rfl hen
    · exact absurd rfl hen
    · exact absurd rfl hen
    · exact absurd rfl hen
    · decide
    · exact absurd rfl hen
  · obtain rfl : u = 0 := by have : (2 : Nat) ^ 1 = 2 := rfl; omega
    decide

/-- **Negative port-misread tooth:** port 2 of lane 0 holding `[8]` instead of `[9]` yields a
nonzero `adjRowsDefect` at row `(p = 2, u = 0)`. -/
theorem tooth_adj_rows_bad_port :
    adjRowsDefect 2 1 3 1 rowsPort3En rowsPort3Bad chainRec (fun _ => 1)
      [0, 0, 0, 0, 0, 0] [1] [0, 1, 0] 0 ≠ (zero : Int) := by
  decide

/-- **Negative second-chain tooth:** two active lanes with zero ports enabled in lane 0 has zero
shift defect (`μ_c = 0`) and nonzero combined chain defect (`μ_c = 1`). -/
theorem tooth_adj_rows_second_chain :
    adjRowsShiftDefect 2 1 3 1 twoEn rowsPort3Val (· + 1) (nextRec 1 1 chainRec)
        [0, 0, 0, 0, 0, 0] [1] [0, 0, 0] = (zero : Int)
      ∧ adjRowsDefect 2 1 3 1 twoEn rowsPort3Val chainRec (fun _ => 1)
        [0, 0, 0, 0, 0, 0] [1] [0, 0, 0] 1 ≠ (zero : Int) := by
  decide

section Char2Tooth

attribute [local instance] Dsig.Piop.PointerLink.boolDomain

/-- Over `GF(2)` (`Bool`), three ports (`P = 3, pv = 2`), two active lanes (`m = 1`): BOTH port 0
and port 1 are enabled in lane 0 (`1 + 1 = 0 ≠ 1` in characteristic 2), both honestly holding
lane 1's record `[9]`. -/
def gf2TwoPortsEn : Nat → Nat → Bool := fun p u => decide ((p = 0 ∨ p = 1) ∧ u = 0)
def gf2TwoPortsVal : Nat → Nat → List Nat := fun p u => if (p = 0 ∨ p = 1) ∧ u = 0 then [9] else [0]

/-- **Characteristic-2 negative tooth:** with two honest ports enabled in lane 0 before active
lane 1, the shift defect vanishes (`= false`), while the char-2 chain defect (`1 + (1 + 1) = 1 ≠ 0`)
is NONZERO and rejects the forged double-enabled lane! -/
theorem tooth_adj_rows_char2_two_ports_breaks :
    adjRowsShiftDefect 2 1 3 1 gf2TwoPortsEn gf2TwoPortsVal (· + 1) (nextRec 1 1 chainRec)
        [false, false, false, false, false, false] [true] [false, false, false] = (zero : Bool)
      ∧ adjRowsDefect 2 1 3 1 gf2TwoPortsEn gf2TwoPortsVal chainRec (fun _ => true)
        [false, false, false, false, false, false] [true] [false, false, false] true ≠ (zero : Bool) := by
  decide

end Char2Tooth

end AdjacentPortsAsRowsTeeth

#assert_std_axioms adjRowsChain_cube_eq adjRowsChainRow_char2 affine_zero_count
  adjacent_ports_as_rows_port_rejects adjacent_ports_as_rows_chain_rejects
  adjacent_ports_as_rows_rejects adjacent_ports_as_rows_complete
  tooth_adj_rows_honest tooth_adj_rows_bad_port tooth_adj_rows_second_chain
  tooth_adj_rows_char2_two_ports_breaks

/-! ## 7. One check per segment (`AdjacentLinkCo` groups)

`AdjacentLinkCo` groups the hosts of one segment read with one geometry and runs ONE shift check
over the group's rows `x = p + 2^pv · u`: every host's ports padded to the group's `pv` port
variables (`P_j ≤ 2^pv`), and every host's defect (`adjRowsShiftDefect` with its own pointer `σ`
into its own entries, and for a chain host its chain defect) batched by independent weights `w`
(the Rust `μ_k`, `μ_c,k`, drawn after the bind, in the order of `GHost.comps`). The compression
`γ` is the link's, as long as the widest record (`C`); a host of fewer columns reads its first
ones, which is the defect of its tuples padded with zero words (`portDefect_pad`).

* `adjRows_shift_rejects`: one host's misread port leaves its shift defect zero on at most
  `((6 + C) + (pv + m)) / |S|` of `(τ_b, γ, τ)`, any `σ`, any `entry`, records of `≤ C` columns.
* `adjRows_chain_rejects`: a chain host's broken chain leaves its chain defect zero on at most
  `m / |S|` of them.
* `batch_rejects`: a random linear combination of a list of values one of which is nonzero
  vanishes on at most `1 / |S|` of the weights (`Twist.Shared.affine_zero_count`).
* `group_defect_rejects`: if some host of the group is broken (`GHost.Broken`), the group defect
  vanishes on at most `((6 + C) + (pv + m) + 1) / |S|` of the coins `(τ_b, γ, τ, w)`.
* `group_defect_complete`: if no host is broken, it is zero at every coin.
* `group_check_sound`: the one degree-3 sum-check over the group's rows composed with it. The
  sum-check is the one over the prover's tables as `Twist.Term`s (`groupTerms`): it starts at the
  group defect (`cubeSum_groupTerms`) and ends at `Σ_i w_i` of the hosts' finals (`groupFinal`, the
  Rust `shift_final_eval`) on the tables' extensions (`evalMle_groupTerms`, `groupTrueVals`), so
  `Twist.sumcheck_sound_terms` carries it with no oracle taken as a hypothesis. -/

section Groups

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

omit [DecidableEq R] in
theorem dotList_replicate_zero : ∀ (γ : List R) (k : Nat), dotList γ (List.replicate k zero) = zero
  | [], _ => by cases ‹Nat› <;> rfl
  | _ :: _, 0 => rfl
  | c :: γ, k + 1 => by
    show add (mul c zero) (dotList γ (List.replicate k zero)) = zero
    rw [dotList_replicate_zero γ k, LawfulCommRing.mul_zero, add_zero]

omit [DecidableEq R] in
theorem dotList_append_zeros : ∀ (γ xs : List R) (k : Nat),
    dotList γ (xs ++ List.replicate k zero) = dotList γ xs
  | [], xs, k => by cases xs <;> cases k <;> rfl
  | _ :: γ, [], k => by rw [List.nil_append, dotList_replicate_zero]; rfl
  | c :: γ, x :: xs, k => by
    show add (mul c x) (dotList γ (xs ++ List.replicate k zero)) = add (mul c x) (dotList γ xs)
    rw [dotList_append_zeros γ xs k]

omit [DecidableEq R] in
/-- Zero words past a tuple add nothing to its compressed coordinate, whatever `γ`. -/
theorem coord_pad (τb γ : List R) (ws : List Nat) (k : Nat) :
    coord τb γ (ws ++ List.replicate k 0) = coord τb γ ws := by
  unfold coord
  rw [linComb_eq_dot, linComb_eq_dot, List.map_append, List.map_replicate, compress_zero,
    dotList_append_zeros]

omit [DecidableEq R] in
/-- **Padding.** Two tuples padded with the same zero words have the defect of the tuples: a host
of `C_j` columns read with the link's `γ` of `C ≥ C_j` coins. -/
theorem portDefect_pad (τb γ : List R) (e p : List Nat) (k : Nat) :
    portDefect τb γ (e ++ List.replicate k 0) (p ++ List.replicate k 0) = portDefect τb γ e p := by
  unfold portDefect
  rw [coord_pad, coord_pad]

/-- **One host's shift defect over the group's rows rejects** (any pointer `σ`, any entries, a
record of at most `C` columns read with `C` coins `γ`): if an enabled port `p₀ < P` of lane `u₀`
reads a tuple other than `entry (σ u₀)`, the defect vanishes on at most `((6 + C) + (pv + m))` of
every `|S|` of the coins `(τ_b, γ, τ)`. -/
theorem adjRows_shift_rejects (S : List R) (hS : S.Nodup) (pv m P C : Nat) (hP : P ≤ 2 ^ pv)
    (en : Nat → Nat → R) (port : Nat → Nat → List Nat) (σ : Nat → Nat) (entry : Nat → List Nat)
    (p₀ u₀ : Nat) (hp : p₀ < P) (hu : u₀ < 2 ^ m) (hen : en p₀ u₀ ≠ zero)
    (hlp : (port p₀ u₀).length ≤ C) (hle : (entry (σ u₀)).length = (port p₀ u₀).length)
    (hwp : ∀ x ∈ port p₀ u₀, x < 2 ^ 64) (hwe : ∀ x ∈ entry (σ u₀), x < 2 ^ 64)
    (hbad : entry (σ u₀) ≠ port p₀ u₀) :
    ((tuples S ((6 + C) + (pv + m))).filter (fun y => decide
        (adjRowsShiftDefect pv m P 0 en port σ entry
          ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)) = zero))).length
        * S.length
      ≤ ((6 + C) + (pv + m)) * S.length ^ ((6 + C) + (pv + m)) := by
  let k := C - (port p₀ u₀).length
  let e' := entry (σ u₀) ++ List.replicate k 0
  let p' := port p₀ u₀ ++ List.replicate k 0
  have hlp' : p'.length = C := by
    show (port p₀ u₀ ++ List.replicate k 0).length = C
    rw [List.length_append, List.length_replicate]; omega
  have hle' : e'.length = p'.length := by
    show (entry (σ u₀) ++ List.replicate k 0).length = (port p₀ u₀ ++ List.replicate k 0).length
    rw [List.length_append, List.length_append, hle]
  have hpad : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) → ∀ x ∈ l ++ List.replicate k 0, x < 2 ^ 64 := by
    intro l hl x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hl x hx
    · rw [List.eq_of_mem_replicate hx]; decide
  have hne' : e' ≠ p' := fun h => hbad (List.append_inj_left h hle)
  have hpd := port_defect_rejects S hS e' p' hle' (hpad _ hwe) (hpad _ hwp) hne'
  rw [hlp'] at hpd
  have hp' : p₀ < 2 ^ pv := Nat.lt_of_lt_of_le hp hP
  have hx0 : p₀ + 2 ^ pv * u₀ < 2 ^ (pv + m) := by
    rw [Nat.pow_add]
    calc p₀ + 2 ^ pv * u₀ < 2 ^ pv + 2 ^ pv * u₀ := by omega
      _ = 2 ^ pv * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ pv * 2 ^ m := Nat.mul_le_mul_left _ hu
  have hmod : (p₀ + 2 ^ pv * u₀) % 2 ^ pv = p₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']
  have hdiv : (p₀ + 2 ^ pv * u₀) / 2 ^ pv = u₀ := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos pv), Nat.div_eq_of_lt hp', Nat.zero_add]
  refine count_compose S (6 + C) (pv + m) (6 + C) (pv + m)
    (fun a => decide (portDefect (a.take 6) (a.drop 6) e' p' = zero)) _ hpd (fun a ha hAa => ?_)
  have hla := tuples_length S (6 + C) a ha
  have hpd_ne : portDefect (a.take 6) (a.drop 6) (entry (σ u₀)) (port p₀ u₀) ≠ zero := by
    intro h0
    have h0' : portDefect (a.take 6) (a.drop 6) e' p' = zero := by
      show portDefect _ _ (entry (σ u₀) ++ List.replicate k 0) (port p₀ u₀ ++ List.replicate k 0) = zero
      rw [portDefect_pad]; exact h0
    rw [decide_eq_true h0'] at hAa
    exact absurd hAa (by decide)
  have hcg : (tuples S (pv + m)).filter (fun τ => decide
        (adjRowsShiftDefect pv m P 0 en port σ entry
          (((a ++ τ).take (6 + C)).take 6) (((a ++ τ).take (6 + C)).drop 6)
          ((a ++ τ).drop (6 + C)) = zero))
      = (tuples S (pv + m)).filter (fun τ => decide
        (adjRowsShiftDefect pv m P 0 en port σ entry (a.take 6) (a.drop 6) τ = zero)) := by
    apply List.filter_congr
    intro τ _
    rw [← hla, List.take_left, List.drop_left]
  rw [hcg]
  refine mle_zero_count S hS _ (pv + m) ⟨p₀ + 2 ^ pv * u₀, hx0, ?_⟩
  show mul (portRows pv P en (p₀ + 2 ^ pv * u₀))
    (portDefect (a.take 6) (a.drop 6) (entry (σ ((p₀ + 2 ^ pv * u₀) / 2 ^ pv)))
      (port ((p₀ + 2 ^ pv * u₀) % 2 ^ pv) ((p₀ + 2 ^ pv * u₀) / 2 ^ pv))) ≠ zero
  rw [portRows_at pv P en p₀ u₀ hp hP, hmod, hdiv]
  exact LawfulIntegralDomain.mul_ne_zero hen hpd_ne

/-- **A chain host's broken chain rejects**: an active lane `u₀ + 1` after a lane whose enables do
not sum to one leaves the chain defect `mle (chainTerm ..) τ_u` zero on at most `m` of every
`|S|` of the coins `(τ_b, γ, τ)`. -/
theorem adjRows_chain_rejects (S : List R) (hS : S.Nodup) (pv m P C : Nat) (en : Nat → Nat → R)
    (act : Nat → R) (u₀ : Nat) (hu : u₀ + 1 < 2 ^ m) (hact : act (u₀ + 1) ≠ zero)
    (he : rowEnSum P en u₀ ≠ one) :
    ((tuples S ((6 + C) + (pv + m))).filter (fun y => decide
        (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) = zero))).length * S.length
      ≤ m * S.length ^ ((6 + C) + (pv + m)) := by
  have hterm : chainTerm m act (rowEnSum P en) u₀ ≠ zero := by
    unfold chainTerm nextTab
    rw [ite_eq_left hu]
    exact LawfulIntegralDomain.mul_ne_zero hact (fun h => he (eq_of_sub_eq_zero h).symm)
  have hnone : ∀ n, ((tuples S n).filter (fun _ => false)).length * S.length ≤ 0 * S.length ^ n := by
    intro n
    have hf : (tuples S n).filter (fun _ => false) = [] := by
      induction tuples S n with
      | nil => rfl
      | cons _ _ ih => simp [List.filter, ih]
    simp [hf]
  have hstep : ∀ a, a ∈ tuples S (6 + C) →
      ((tuples S (pv + m)).filter (fun τ => decide
          (mle (chainTerm m act (rowEnSum P en)) (((a ++ τ).drop (6 + C)).drop pv) = zero))).length
        * S.length
      ≤ m * S.length ^ (pv + m) := by
    intro a ha
    have hla := tuples_length S (6 + C) a ha
    have hcg1 : (tuples S (pv + m)).filter (fun τ => decide
          (mle (chainTerm m act (rowEnSum P en)) (((a ++ τ).drop (6 + C)).drop pv) = zero))
        = (tuples S (pv + m)).filter (fun τ => decide
          (mle (chainTerm m act (rowEnSum P en)) (τ.drop pv) = zero)) := by
      apply List.filter_congr; intro τ _; rw [← hla, List.drop_left]
    rw [hcg1]
    have hsub := count_compose S pv m 0 m (fun _ => false)
      (fun τ => decide (mle (chainTerm m act (rowEnSum P en)) (τ.drop pv) = zero)) (hnone pv)
      (fun τπ hπ _ => by
        have hlπ := tuples_length S pv τπ hπ
        have hcg2 : (tuples S m).filter (fun τu => decide
              (mle (chainTerm m act (rowEnSum P en)) ((τπ ++ τu).drop pv) = zero))
            = (tuples S m).filter (fun τu => decide
              (mle (chainTerm m act (rowEnSum P en)) τu = zero)) := by
          apply List.filter_congr; intro τu _; rw [← hlπ, List.drop_left]
        rw [hcg2]
        exact mle_zero_count S hS (chainTerm m act (rowEnSum P en)) m ⟨u₀, by omega, hterm⟩)
    simpa using hsub
  have hfull := count_compose S (6 + C) (pv + m) 0 m (fun _ => false)
    (fun y => decide (mle (chainTerm m act (rowEnSum P en)) ((y.drop (6 + C)).drop pv) = zero))
    (hnone (6 + C)) (fun a ha _ => hstep a ha)
  simpa using hfull

/-- **A random combination rejects.** If at every first-stage coin `y` the value `c y` is one of
the list `comps y` (of `nw` values) and `c y` vanishes on at most `X` of every `|S|` of the `y`,
the combination `Σ_i w_i (comps y)_i` vanishes on at most `X + 1` of every `|S|` of the `(y, w)`. -/
theorem batch_rejects (S : List R) (hS : S.Nodup) (a nw X : Nat) (comps : List R → List R)
    (hlen : ∀ y, (comps y).length = nw) (c : List R → R) (hc : ∀ y, c y ∈ comps y)
    (hA : ((tuples S a).filter (fun y => decide (c y = zero))).length * S.length ≤ X * S.length ^ a) :
    ((tuples S (a + nw)).filter (fun z => decide
        (linComb zero (comps (z.take a)) (z.drop a) = zero))).length * S.length
      ≤ (X + 1) * S.length ^ (a + nw) := by
  refine count_compose S a nw X 1 (fun y => decide (c y = zero)) _ hA (fun y hy hAy => ?_)
  have hly := tuples_length S a y hy
  have hne : c y ≠ zero := by
    intro h0; rw [decide_eq_true h0] at hAy; exact absurd hAy (by decide)
  have hcg : (tuples S nw).filter (fun s => decide
        (linComb zero (comps ((y ++ s).take a)) ((y ++ s).drop a) = zero))
      = (tuples S nw).filter (fun s => decide (linComb zero (comps y) s = zero)) := by
    apply List.filter_congr; intro s _; rw [← hly, List.take_left, List.drop_left]
  rw [hcg, Nat.one_mul]
  have h := Dsig.Piop.Twist.Shared.affine_zero_count S hS (comps y) zero ⟨c y, hc y, hne⟩
  rwa [hlen y] at h

/-- A host of a group: `P` ports (`en`, the tuple each reads), the entry each lane's ports must
hold (`entry (σ u)`), and for a chain host the active-lane table `act` (`AdjacentHost::chain`). -/
structure GHost (R : Type) where
  P : Nat
  en : Nat → Nat → R
  port : Nat → Nat → List Nat
  σ : Nat → Nat
  entry : Nat → List Nat
  act : Option (Nat → R)

/-- A host's defects over the group's rows, in its weights' order: the shift defect, then for a
chain host the chain defect at `τ_u = τ.drop pv`. -/
def GHost.comps (pv m : Nat) (h : GHost R) (τb γ τ : List R) : List R :=
  adjRowsShiftDefect pv m h.P 0 h.en h.port h.σ h.entry τb γ τ ::
    (match h.act with
     | some act => [mle (chainTerm m act (rowEnSum h.P h.en)) (τ.drop pv)]
     | none => [])

/-- A host's weights: `μ_k`, and `μ_c,k` for a chain host. -/
def GHost.weights (h : GHost R) : Nat :=
  match h.act with
  | some _ => 2
  | none => 1

/-- A host is broken: an enabled port reads a tuple other than its target entry, or (a chain host)
an active lane follows a lane whose port enables do not sum to one. -/
def GHost.Broken (m C : Nat) (h : GHost R) : Prop :=
  (∃ p₀ u₀, p₀ < h.P ∧ u₀ < 2 ^ m ∧ h.en p₀ u₀ ≠ zero ∧ (h.port p₀ u₀).length ≤ C
      ∧ (h.entry (h.σ u₀)).length = (h.port p₀ u₀).length
      ∧ (∀ x ∈ h.port p₀ u₀, x < 2 ^ 64) ∧ (∀ x ∈ h.entry (h.σ u₀), x < 2 ^ 64)
      ∧ h.entry (h.σ u₀) ≠ h.port p₀ u₀)
  ∨ (∃ act, h.act = some act ∧ ∃ u₀, u₀ + 1 < 2 ^ m ∧ act (u₀ + 1) ≠ zero ∧ rowEnSum h.P h.en u₀ ≠ one)

/-- The group's defects at the first-stage coins `y = τ_b ++ γ ++ τ` (`6`, `C`, `pv + m`). -/
def groupComps (pv m C : Nat) (hs : List (GHost R)) (y : List R) : List R :=
  hs.flatMap fun h => h.comps pv m ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C))

/-- The group's weights. -/
def groupWeights (hs : List (GHost R)) : Nat := (hs.map GHost.weights).sum

/-- **The group defect** at the coins `z = τ_b ++ γ ++ τ ++ w`: `Σ_i w_i D_i`. -/
def groupDefect (pv m C : Nat) (hs : List (GHost R)) (z : List R) : R :=
  linComb zero (groupComps pv m C hs (z.take ((6 + C) + (pv + m)))) (z.drop ((6 + C) + (pv + m)))

omit [DecidableEq R] in
theorem groupComps_length (pv m C : Nat) (hs : List (GHost R)) (y : List R) :
    (groupComps pv m C hs y).length = groupWeights hs := by
  unfold groupComps groupWeights
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro h _
  unfold GHost.comps GHost.weights
  cases h.act <;> rfl

/-- **The group check rejects.** If some host of the group is broken, the group defect vanishes
on at most `(6 + C) + (pv + m) + 1` of every `|S|` of the coins `(τ_b, γ, τ, w)`. -/
theorem group_defect_rejects (S : List R) (hS : S.Nodup) (pv m C : Nat) (hs : List (GHost R))
    (hP : ∀ h ∈ hs, h.P ≤ 2 ^ pv) (hbad : ∃ h ∈ hs, h.Broken m C) :
    ((tuples S (((6 + C) + (pv + m)) + groupWeights hs)).filter (fun z => decide
        (groupDefect pv m C hs z = zero))).length * S.length
      ≤ (((6 + C) + (pv + m)) + 1) * S.length ^ (((6 + C) + (pv + m)) + groupWeights hs) := by
  obtain ⟨h, hh, hb⟩ := hbad
  have hlen := groupComps_length pv m C hs
  rcases hb with ⟨p₀, u₀, hp, hu, hen, hlp, hle, hwp, hwe, hne⟩ | ⟨act, hact, u₀, hu, ha, he⟩
  · refine batch_rejects S hS _ _ _ (groupComps pv m C hs) hlen
      (fun y => adjRowsShiftDefect pv m h.P 0 h.en h.port h.σ h.entry
        ((y.take (6 + C)).take 6) ((y.take (6 + C)).drop 6) (y.drop (6 + C)))
      (fun y => List.mem_flatMap.mpr ⟨h, hh, List.mem_cons_self ..⟩)
      (adjRows_shift_rejects S hS pv m h.P C (hP h hh) h.en h.port h.σ h.entry p₀ u₀ hp hu hen hlp
        hle hwp hwe hne)
  · have hb := batch_rejects S hS _ _ _ (groupComps pv m C hs) hlen
      (fun y => mle (chainTerm m act (rowEnSum h.P h.en)) ((y.drop (6 + C)).drop pv))
      (fun y => List.mem_flatMap.mpr ⟨h, hh, by
        unfold GHost.comps; rw [hact]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
      (adjRows_chain_rejects S hS pv m h.P C h.en act u₀ hu ha he)
    exact Nat.le_trans hb (Nat.mul_le_mul_right _ (by omega))

/-- **The group check is complete**: if no enabled port of any host misreads and every chain
holds, the group defect is zero at every coin. -/
theorem group_defect_complete (pv m C : Nat) (hs : List (GHost R))
    (hok : ∀ h ∈ hs, ∀ p u, p < h.P → u < 2 ^ m → h.en p u ≠ zero → h.port p u = h.entry (h.σ u))
    (hchain : ∀ h ∈ hs, ∀ act, h.act = some act →
      ∀ u, u + 1 < 2 ^ m → act (u + 1) ≠ zero → rowEnSum h.P h.en u = one)
    (z : List R) (hz : z.length = ((6 + C) + (pv + m)) + groupWeights hs) :
    groupDefect pv m C hs z = zero := by
  unfold groupDefect
  apply Dsig.Piop.Twist.Shared.linComb_allZero
  intro d hd
  unfold groupComps at hd
  obtain ⟨h, hh, hd⟩ := List.mem_flatMap.mp hd
  have hτ : ((z.take ((6 + C) + (pv + m))).drop (6 + C)).length = pv + m := by
    rw [List.length_drop, List.length_take, hz]; omega
  generalize ((z.take ((6 + C) + (pv + m))).drop (6 + C)) = τ at hd hτ
  unfold GHost.comps at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · unfold adjRowsShiftDefect
    rw [mle_congr τ (w := fun _ => (zero : R)) ?_, mle_const]
    intro x hx
    rw [hτ, Nat.pow_add] at hx
    have hdiv : x / 2 ^ pv < 2 ^ m := Nat.div_lt_of_lt_mul hx
    unfold portRows
    by_cases hp : x % 2 ^ pv < h.P
    · rw [ite_eq_left hp]
      by_cases he : h.en (x % 2 ^ pv) (x / 2 ^ pv) = zero
      · rw [he, LawfulCommRing.zero_mul]
      · rw [hok h hh _ _ hp hdiv he]
        unfold portDefect
        rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
    · rw [ite_eq_right hp, LawfulCommRing.zero_mul]
  · cases hact : h.act with
    | none => rw [hact] at hd; exact absurd hd (List.not_mem_nil)
    | some act =>
      rw [hact, List.mem_singleton] at hd
      subst hd
      rw [mle_congr (τ.drop pv) (w := fun _ => (zero : R)) ?_, mle_const]
      intro u _
      unfold chainTerm nextTab
      by_cases hu : u + 1 < 2 ^ m
      · rw [ite_eq_left hu]
        by_cases ha : act (u + 1) = zero
        · rw [ha, LawfulCommRing.zero_mul]
        · rw [hchain h hh act hact u hu ha, LawfulCommRing.sub_self, LawfulCommRing.mul_zero]
      · rw [ite_eq_right hu, LawfulCommRing.zero_mul]

/-- The values the shift check ends with for one host: `(en, P, N, E)` (`E` read for a chain host
alone). -/
abbrev GVals (R : Type) := R × R × R × R

/-- A host's finals at `ρ` on its sent values (the Rust `shift_final_eval`, per weight):
`eq(τ, ρ) en (N - P)`, and for a chain host `eq(τ_u, ρ_u) E (δ₀(π) - en)`, `δ₀(π) = eq(0…0, π)`
(the Rust `eq_at_index(pi, 0)`). -/
def GHost.finals (pv : Nat) (h : GHost R) (τ ρ : List R) (v : GVals R) : List R :=
  mul (eqPoints τ ρ) (mul v.1 (sub v.2.2.1 v.2.1)) ::
    (match h.act with
     | some _ => [mul (eqPoints (τ.drop pv) (ρ.drop pv))
         (mul v.2.2.2 (sub (eqPoints (List.replicate pv zero) (ρ.take pv)) v.1))]
     | none => [])

/-- **The group's final** at the coins `z` and the point `ρ` on the sent values, one per host:
`Σ_i w_i` of the hosts' finals. -/
def groupFinal (pv m C : Nat) (hs : List (GHost R)) (z ρ : List R) (vals : List (GVals R)) : R :=
  linComb zero ((hs.zip vals).flatMap fun hv =>
      hv.1.finals pv ((z.take ((6 + C) + (pv + m))).drop (6 + C)) ρ hv.2)
    (z.drop ((6 + C) + (pv + m)))

/-- The group's verifier at the coins `z` and the challenges `ρ`: the degree-3 sum-check from `0`
(prover strategy `Prv z`) passes every round and ends at the group's final on the values the
prover sends. -/
def groupAccepts (pv m C : Nat) (hs : List (GHost R)) (Prv : List R → List R → UniPoly R)
    (vals : List R → List R → List (GVals R)) (z ρ : List R) : Bool :=
  match scRun (Prv z) (fun _ => 3) [] zero ρ with
  | some c => decide (c = groupFinal pv m C hs z ρ (vals z ρ))
  | none => false

/-! ### The tables the prover's shift check runs on -/

/-- `en` over the group's rows (`0` on padding rows). -/
def GHost.enT (pv : Nat) (h : GHost R) : Nat → R := portRows pv h.P h.en

/-- `P`, the ports' compressed tuples, over the rows (`0` on padding rows). -/
def GHost.portT (pv : Nat) (h : GHost R) (τb γ : List R) : Nat → R :=
  portRows pv h.P (fun p u => coord τb γ (h.port p u))

/-- `N`, the compressed target entry of the row's lane, broadcast across the port variables. -/
def GHost.entryT (pv : Nat) (h : GHost R) (τb γ : List R) : Nat → R :=
  fun x => coord τb γ (h.entry (h.σ (x / 2 ^ pv)))

/-- `E`, the next lane's active bit, broadcast across the port variables. -/
def actT (pv m : Nat) (act : Nat → R) : Nat → R := fun x => nextTab m act (x / 2 ^ pv)

/-- **A host's summand as terms** of the one sum-check (`Twist.Term`, products of tables): with
the weights `w`, `μ eq(τ, ·) en N - μ eq(τ, ·) en P`, and for a chain host
`μ_c eq(τ_u, ·) E δ₀ - μ_c eq(τ_u, ·) E en`. -/
def GHost.terms (pv m : Nat) (h : GHost R) (τb γ τ w : List R) : List (Term R) :=
  [(w.getD 0 zero, [Factor.full (eqTab τ), Factor.full (h.enT pv), Factor.full (h.entryT pv τb γ)]),
   (neg (w.getD 0 zero), [Factor.full (eqTab τ), Factor.full (h.enT pv), Factor.full (h.portT pv τb γ)])] ++
    (match h.act with
     | some act =>
       [(w.getD 1 zero, [Factor.full (fun x => eqTab (τ.drop pv) (x / 2 ^ pv)), Factor.full (actT pv m act),
          Factor.full (fun x => eqTab (List.replicate pv zero) (x % 2 ^ pv))]),
        (neg (w.getD 1 zero), [Factor.full (fun x => eqTab (τ.drop pv) (x / 2 ^ pv)), Factor.full (actT pv m act),
          Factor.full (h.enT pv)])]
     | none => [])

/-- The group's terms: each host's with its own weights. -/
def groupTerms (pv m : Nat) : List (GHost R) → List R → List R → List R → List R → List (Term R)
  | [], _, _, _, _ => []
  | h :: hs, τb, γ, τ, w => h.terms pv m τb γ τ w ++ groupTerms pv m hs τb γ τ (w.drop h.weights)

/-- The values an honest prover sends: the tables' extensions at `ρ`. -/
def GHost.trueVals (pv m : Nat) (h : GHost R) (τb γ ρ : List R) : GVals R :=
  (mle (h.enT pv) ρ, mle (h.portT pv τb γ) ρ, mle (h.entryT pv τb γ) ρ,
    match h.act with
    | some act => mle (actT pv m act) ρ
    | none => zero)

/-- The honest values of the group at the coins `z` and the point `ρ`. -/
def groupTrueVals (pv m C : Nat) (hs : List (GHost R)) (z ρ : List R) : List (GVals R) :=
  hs.map fun h => h.trueVals pv m (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
    (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) ρ

omit [DecidableEq R] in
theorem dotList_append : ∀ (a b w : List R),
    dotList w (a ++ b) = add (dotList w a) (dotList (w.drop a.length) b)
  | [], b, w => by rw [List.nil_append, List.length_nil, List.drop_zero]; cases w <;> exact (zero_add _).symm
  | _ :: _, b, [] => by cases b <;> exact (zero_add _).symm
  | x :: a, b, c :: w => by
    show add (mul c x) (dotList w (a ++ b)) = add (add (mul c x) (dotList w a)) (dotList (w.drop a.length) b)
    rw [dotList_append a b w, add_assoc]

omit [DecidableEq R] in
theorem linComb_append (a b w : List R) :
    linComb zero (a ++ b) w = add (linComb zero a w) (linComb zero b (w.drop a.length)) := by
  rw [linComb_eq_dot, linComb_eq_dot, linComb_eq_dot, zero_add, zero_add, zero_add, dotList_append]

omit [DecidableEq R] in
theorem linComb_one (w : List R) (s : R) : linComb zero [s] w = mul (w.getD 0 zero) s := by
  cases w with
  | nil => show zero = mul zero s; rw [LawfulCommRing.zero_mul]
  | cons c w => show add zero (mul c s) = mul c s; rw [zero_add]

omit [DecidableEq R] in
theorem linComb_two (w : List R) (s t : R) :
    linComb zero [s, t] w = add (mul (w.getD 0 zero) s) (mul (w.getD 1 zero) t) := by
  rw [show [s, t] = [s] ++ [t] from rfl, linComb_append, linComb_one, linComb_one]
  cases w with
  | nil => rfl
  | cons c w => cases w <;> rfl

omit [DecidableEq R] in
theorem cubeSum_append' (a b : List (Term R)) (n : Nat) :
    cubeSum (a ++ b) n = add (cubeSum a n) (cubeSum b n) := by
  unfold cubeSum
  rw [← sumTo_add]
  exact sumTo_congr _ (fun x _ => evalTerms_append a b x)

omit [DecidableEq R] in
/-- A lane table broadcast across `k` low variables reads only the high point. -/
theorem mle_high (f : Nat → R) (k : Nat) (ρ : List R) (hk : k ≤ ρ.length) :
    mle (fun x => f (x / 2 ^ k)) ρ = mle f (ρ.drop k) := by
  have h := mle_blocks (fun x => f (x / 2 ^ k)) (ρ.take k) (ρ.drop k)
  rw [List.take_append_drop] at h
  rw [h]
  have hl : (ρ.take k).length = k := by rw [List.length_take]; omega
  congr 1
  funext K
  rw [mle_congr (ρ.take k) (w := fun _ => f K) (fun u hu => by
    rw [hl] at hu
    show f ((K * 2 ^ (ρ.take k).length + u) / 2 ^ k) = f K
    rw [hl, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hu, Nat.zero_add]),
    mle_const]

omit [DecidableEq R] in
/-- A port table repeated across the lanes reads only the low point. -/
theorem mle_low (g : Nat → R) (k : Nat) (ρ : List R) (hk : k ≤ ρ.length) :
    mle (fun x => g (x % 2 ^ k)) ρ = mle g (ρ.take k) := by
  have h := mle_blocks (fun x => g (x % 2 ^ k)) (ρ.take k) (ρ.drop k)
  rw [List.take_append_drop] at h
  rw [h]
  have hl : (ρ.take k).length = k := by rw [List.length_take]; omega
  rw [mle_congr (ρ.drop k) (w := fun _ => mle g (ρ.take k)) (fun K _ => by
    apply mle_congr
    intro u hu
    rw [hl] at hu
    show g ((K * 2 ^ (ρ.take k).length + u) % 2 ^ k) = g u
    rw [hl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]), mle_const]

omit [DecidableEq R] in
theorem prodAt_three (a b c : Factor R) (x : Nat) :
    prodAt [a, b, c] x = mul (a.tab x) (mul (b.tab x) (mul (c.tab x) one)) := rfl

omit [DecidableEq R] in
theorem prodMle_three (a b c : Factor R) (ρ : List R) :
    prodMle [a, b, c] ρ = mul (mle a.tab ρ) (mul (mle b.tab ρ) (mul (mle c.tab ρ) one)) := rfl

/-- **A host's terms sum to its defects**, combined by its weights. -/
theorem GHost.cubeSum_terms (pv m : Nat) (h : GHost R) (hP : h.P ≤ 2 ^ pv) (τb γ τ w : List R)
    (hτ : τ.length = pv + m) :
    cubeSum (h.terms pv m τb γ τ w) (pv + m) = linComb zero (h.comps pv m τb γ τ) w := by
  have hshift : cubeSum [(w.getD 0 zero, [Factor.full (eqTab τ), Factor.full (h.enT pv),
        Factor.full (h.entryT pv τb γ)]),
      (neg (w.getD 0 zero), [Factor.full (eqTab τ), Factor.full (h.enT pv), Factor.full (h.portT pv τb γ)])]
        (pv + m)
      = mul (w.getD 0 zero) (adjRowsShiftDefect pv m h.P 0 h.en h.port h.σ h.entry τb γ τ) := by
    unfold cubeSum adjRowsShiftDefect
    rw [← hτ, ← sum_eq_mul_eq_mle, ← sumTo_mul_left]
    apply sumTo_congr
    intro x _
    show add (mul _ (prodAt _ x)) (add (mul _ (prodAt _ x)) zero) = _
    rw [prodAt_three, prodAt_three]
    simp only [Factor.full, GHost.enT, GHost.portT, GHost.entryT, portRows]
    split
    · unfold portDefect; field_alg
    · field_alg
  have hchain : ∀ act : Nat → R,
      cubeSum [(w.getD 1 zero, [Factor.full (fun x => eqTab (τ.drop pv) (x / 2 ^ pv)), Factor.full (actT pv m act),
          Factor.full (fun x => eqTab (List.replicate pv zero) (x % 2 ^ pv))]),
        (neg (w.getD 1 zero), [Factor.full (fun x => eqTab (τ.drop pv) (x / 2 ^ pv)), Factor.full (actT pv m act),
          Factor.full (h.enT pv)])] (pv + m)
      = mul (w.getD 1 zero) (mle (chainTerm m act (rowEnSum h.P h.en)) (τ.drop pv)) := by
    intro act
    have hu : (τ.drop pv).length = m := by rw [List.length_drop]; omega
    rw [← adjRowsChain_cube_eq pv m h.P hP h.en act (τ.drop pv) hu]
    unfold cubeSum
    rw [← sumTo_mul_left]
    apply sumTo_congr
    intro x _
    show add (mul _ (prodAt _ x)) (add (mul _ (prodAt _ x)) zero) = _
    rw [prodAt_three, prodAt_three]
    simp only [Factor.full, actT, GHost.enT]
    unfold adjRowsChainRow
    rw [eqTab_zeros pv (x % 2 ^ pv) (Nat.mod_lt _ (Nat.two_pow_pos pv))]
    have hind : (ind 0 (x % 2 ^ pv) : R) = if x % 2 ^ pv = 0 then one else zero := by
      unfold ind; simp [bitVal]
    rw [hind]
    field_alg
  unfold GHost.terms GHost.comps
  cases hact : h.act with
  | none =>
    simp only [List.append_nil]
    rw [hshift, linComb_one]
  | some act =>
    rw [cubeSum_append', hshift, hchain act, linComb_two]

omit [DecidableEq R] in
theorem GHost.comps_length (pv m : Nat) (h : GHost R) (τb γ τ : List R) :
    (h.comps pv m τb γ τ).length = h.weights := by
  unfold GHost.comps GHost.weights
  cases h.act <;> rfl

/-- **The group's terms sum to the group defect** (the start of the one sum-check). -/
theorem cubeSum_groupTerms (pv m C : Nat) (hs : List (GHost R)) (hP : ∀ h ∈ hs, h.P ≤ 2 ^ pv)
    (z : List R) (hz : z.length = ((6 + C) + (pv + m)) + groupWeights hs) :
    cubeSum (groupTerms pv m hs (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
        (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) ((z.take ((6 + C) + (pv + m))).drop (6 + C))
        (z.drop ((6 + C) + (pv + m)))) (pv + m)
      = groupDefect pv m C hs z := by
  unfold groupDefect groupComps
  have hτ : ((z.take ((6 + C) + (pv + m))).drop (6 + C)).length = pv + m := by
    rw [List.length_drop, List.length_take, hz]; omega
  generalize (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6) = τb
  generalize (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) = γ
  generalize ((z.take ((6 + C) + (pv + m))).drop (6 + C)) = τ at hτ
  generalize z.drop ((6 + C) + (pv + m)) = w
  clear hz
  induction hs generalizing w with
  | nil =>
    show cubeSum [] (pv + m) = linComb zero [] w
    rw [show linComb zero ([] : List R) w = zero by cases w <;> rfl]
    exact sumTo_eq_zero _ (fun _ _ => rfl)
  | cons h hs ih =>
    show cubeSum (h.terms pv m τb γ τ w ++ groupTerms pv m hs τb γ τ (w.drop h.weights)) (pv + m) = _
    rw [List.flatMap_cons, cubeSum_append', linComb_append, GHost.comps_length,
      GHost.cubeSum_terms pv m h (hP h List.mem_cons_self) τb γ τ w hτ,
      ih (fun h' hh' => hP h' (List.mem_cons_of_mem _ hh')) (w.drop h.weights)]

omit [DecidableEq R] in
/-- **A host's terms end at its finals on the honest values.** -/
theorem GHost.evalMle_terms (pv m : Nat) (h : GHost R) (τb γ τ w ρ : List R)
    (hτ : τ.length = pv + m) (hρ : ρ.length = pv + m) :
    evalMle (h.terms pv m τb γ τ w) ρ = linComb zero (h.finals pv τ ρ (h.trueVals pv m τb γ ρ)) w := by
  have heq : mle (eqTab τ) ρ = eqPoints τ ρ := mle_eqTab τ ρ (by rw [hτ, hρ])
  have hshift : evalMle [(w.getD 0 zero, [Factor.full (eqTab τ), Factor.full (h.enT pv),
        Factor.full (h.entryT pv τb γ)]),
      (neg (w.getD 0 zero), [Factor.full (eqTab τ), Factor.full (h.enT pv), Factor.full (h.portT pv τb γ)])] ρ
      = mul (w.getD 0 zero) (mul (eqPoints τ ρ)
          (mul (mle (h.enT pv) ρ) (sub (mle (h.entryT pv τb γ) ρ) (mle (h.portT pv τb γ) ρ)))) := by
    show add (mul _ (prodMle _ ρ)) (add (mul _ (prodMle _ ρ)) zero) = _
    rw [prodMle_three, prodMle_three]
    simp only [Factor.full]
    rw [heq]
    field_alg
  unfold GHost.terms GHost.finals GHost.trueVals
  cases hact : h.act with
  | none =>
    simp only [List.append_nil]
    rw [hshift, linComb_one]
  | some act =>
    have hU : mle (fun x => eqTab (τ.drop pv) (x / 2 ^ pv)) ρ = eqPoints (τ.drop pv) (ρ.drop pv) := by
      rw [mle_high _ pv ρ (by omega), mle_eqTab _ _ (by rw [List.length_drop, List.length_drop, hτ, hρ])]
    have hZ : mle (fun x => eqTab (List.replicate pv zero) (x % 2 ^ pv)) ρ
        = eqPoints (List.replicate pv zero) (ρ.take pv) := by
      rw [mle_low _ pv ρ (by omega), mle_eqTab _ _ (by rw [List.length_replicate, List.length_take]; omega)]
    rw [evalMle_append, hshift, linComb_two]
    congr 1
    show add (mul _ (prodMle _ ρ)) (add (mul _ (prodMle _ ρ)) zero) = _
    rw [prodMle_three, prodMle_three]
    simp only [Factor.full]
    rw [hU, hZ]
    field_alg

omit [DecidableEq R] in
theorem GHost.finals_length (pv : Nat) (h : GHost R) (τ ρ : List R) (v : GVals R) :
    (h.finals pv τ ρ v).length = h.weights := by
  unfold GHost.finals GHost.weights
  cases h.act <;> rfl

omit [DecidableEq R] in
/-- **The group's terms end at the group's final on the honest values.** -/
theorem evalMle_groupTerms (pv m C : Nat) (hs : List (GHost R)) (z ρ : List R)
    (hz : z.length = ((6 + C) + (pv + m)) + groupWeights hs) (hρ : ρ.length = pv + m) :
    evalMle (groupTerms pv m hs (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
        (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) ((z.take ((6 + C) + (pv + m))).drop (6 + C))
        (z.drop ((6 + C) + (pv + m)))) ρ
      = groupFinal pv m C hs z ρ (groupTrueVals pv m C hs z ρ) := by
  unfold groupFinal groupTrueVals
  have hτ : ((z.take ((6 + C) + (pv + m))).drop (6 + C)).length = pv + m := by
    rw [List.length_drop, List.length_take, hz]; omega
  generalize (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6) = τb
  generalize (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) = γ
  generalize ((z.take ((6 + C) + (pv + m))).drop (6 + C)) = τ at hτ
  generalize z.drop ((6 + C) + (pv + m)) = w
  clear hz
  induction hs generalizing w with
  | nil => show zero = linComb zero [] w; cases w <;> rfl
  | cons h hs ih =>
    show evalMle (h.terms pv m τb γ τ w ++ groupTerms pv m hs τb γ τ (w.drop h.weights)) ρ = _
    rw [List.map_cons, List.zip_cons_cons, List.flatMap_cons, evalMle_append, linComb_append,
      GHost.finals_length, GHost.evalMle_terms pv m h τb γ τ w ρ hτ hρ, ih (w.drop h.weights)]

omit [DecidableEq R] in
theorem groupTerms_valid (pv m : Nat) : ∀ (hs : List (GHost R)) (τb γ τ w : List R),
    TermsValid (groupTerms pv m hs τb γ τ w) ∧ ∀ t ∈ groupTerms pv m hs τb γ τ w, ∀ i, termDeg t i ≤ 3
  | [], _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | h :: hs, τb, γ, τ, w => by
    have ih := groupTerms_valid pv m hs τb γ τ (w.drop h.weights)
    have hh : TermsValid (h.terms pv m τb γ τ w) ∧ ∀ t ∈ h.terms pv m τb γ τ w, ∀ i, termDeg t i ≤ 3 := by
      unfold GHost.terms
      cases h.act with
      | none =>
        refine ⟨fun t ht f hf => ?_, fun t ht i => ?_⟩
        · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;>
              exact Factor.full_valid _)
        · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]
      | some act =>
        refine ⟨fun t ht f hf => ?_, fun t ht i => ?_⟩
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl | rfl <;>
              exact Factor.full_valid _)
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp [termDeg, Factor.full]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact hh.1 t ht
      · exact ih.1 t ht
    · rcases List.mem_append.mp ht with ht | ht
      · exact hh.2 t ht
      · exact ih.2 t ht

/-- **Soundness of the group check** (ONE shift check for every host of a segment). If some host
of the group is broken, the coins and challenges `(z, ρ) ∈ S^n × S^(pv + m)` on which the verifier
accepts and the values the prover sends at `ρ` are the tables' extensions there
(`groupTrueVals`) number at most `(((6 + C) + (pv + m) + 1) + 3 (pv + m)) · |S|^(n + pv + m) / |S|`,
`n` the coins `(τ_b, γ, τ, w)`. The sum-check is the one over the group's terms (`groupTerms`, what
the prover's tables are): its start is the group defect (`cubeSum_groupTerms`) and its end the
group's final on the honest values (`evalMle_groupTerms`); `Twist.sumcheck_sound_terms` carries it. -/
theorem group_check_sound (S : List R) (hS : S.Nodup) (pv m C : Nat) (hs : List (GHost R))
    (hP : ∀ h ∈ hs, h.P ≤ 2 ^ pv) (hbad : ∃ h ∈ hs, h.Broken m C)
    (Prv : List R → List R → UniPoly R) (vals : List R → List R → List (GVals R)) :
    ((tuples S ((((6 + C) + (pv + m)) + groupWeights hs) + (pv + m))).filter (fun w =>
        groupAccepts pv m C hs Prv vals (w.take (((6 + C) + (pv + m)) + groupWeights hs))
          (w.drop (((6 + C) + (pv + m)) + groupWeights hs))
        && decide (vals (w.take (((6 + C) + (pv + m)) + groupWeights hs))
            (w.drop (((6 + C) + (pv + m)) + groupWeights hs))
          = groupTrueVals pv m C hs (w.take (((6 + C) + (pv + m)) + groupWeights hs))
            (w.drop (((6 + C) + (pv + m)) + groupWeights hs))))).length * S.length
      ≤ ((((6 + C) + (pv + m)) + 1) + (pv + m) * 3)
          * S.length ^ ((((6 + C) + (pv + m)) + groupWeights hs) + (pv + m)) := by
  have hA := group_defect_rejects S hS pv m C hs hP hbad
  refine count_compose S _ (pv + m) _ ((pv + m) * 3) _ _ hA (fun z hz hAz => ?_)
  have hlz := tuples_length S _ z hz
  let ts := groupTerms pv m hs (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
    (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) ((z.take ((6 + C) + (pv + m))).drop (6 + C))
    (z.drop ((6 + C) + (pv + m)))
  have hvd := groupTerms_valid pv m hs (((z.take ((6 + C) + (pv + m))).take (6 + C)).take 6)
    (((z.take ((6 + C) + (pv + m))).take (6 + C)).drop 6) ((z.take ((6 + C) + (pv + m))).drop (6 + C))
    (z.drop ((6 + C) + (pv + m)))
  have hclaim : (zero : R) ≠ cubeSum ts (pv + m) := by
    show zero ≠ cubeSum (groupTerms _ _ _ _ _ _ _) _
    rw [cubeSum_groupTerms pv m C hs hP z hlz]
    intro h0
    rw [decide_eq_true h0.symm] at hAz
    exact absurd hAz (by decide)
  have hsc := sumcheck_sound_terms S hS (pv + m) ts hvd.1 (fun _ => 3) (fun t ht i => hvd.2 t ht i)
    (Prv z) zero hclaim
  rw [degSum_const _ 3 (pv + m) 0 (fun _ _ => rfl)] at hsc
  refine Nat.le_trans (Nat.mul_le_mul_right S.length (length_filter_mono (tuples S (pv + m)) _ _
    (fun ρ hρ hacc => ?_))) hsc
  have hρl := tuples_length S (pv + m) ρ hρ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  rw [← hlz, List.take_left, List.drop_left] at hacc
  obtain ⟨hacc, htrue⟩ := hacc
  unfold groupAccepts at hacc
  split at hacc
  · rename_i c hrun
    have hc := of_decide_eq_true hacc
    apply decide_eq_true
    show scRun (Prv z) (fun _ => 3) [] zero ρ = some (evalMle (groupTerms _ _ _ _ _ _ _) ρ)
    rw [hrun, hc, htrue, evalMle_groupTerms pv m C hs z ρ hlz hρl]
  · exact absurd hacc (by decide)

end Groups

section GroupTeeth

/-- Two hosts on one segment of two lanes (`m = 1`), one port each (`pv = 0`): a local successor
link and a broadcast of row `0` of a public table, the second's port wrong at lane `1`. -/
def gEn : Nat → Nat → Int := fun _ u => if u = 0 then 1 else 0
def gPort : Nat → Nat → List Nat := fun _ u => if u = 0 then [9] else [0]
def gRec : Nat → List Nat := fun u => if u = 1 then [9] else [5]
def gHosts (bad : Bool) : List (GHost Int) :=
  [{ P := 1, en := gEn, port := gPort, σ := (· + 1), entry := nextRec 1 1 gRec, act := none },
   { P := 1, en := fun _ _ => 1, port := fun _ _ => [if bad then 6 else 7], σ := fun _ => 0,
     entry := fun _ => [7], act := none }]

/-- Both honest: zero at these coins. -/
theorem tooth_group_holds :
    groupDefect 0 1 1 (gHosts false) [0, 0, 0, 0, 0, 0, 1, 0, 1, 1] = (0 : Int) := by
  decide

/-- The second host's port wrong: the first host's defect is zero, and with the second's weight
`1` the group defect is not. -/
theorem tooth_group_second_host_breaks :
    groupDefect 0 1 1 (gHosts true) [0, 0, 0, 0, 0, 0, 1, 0, 1, 0] = (0 : Int)
      ∧ groupDefect 0 1 1 (gHosts true) [0, 0, 0, 0, 0, 0, 1, 0, 1, 1] ≠ (0 : Int) := by
  decide

end GroupTeeth

#assert_std_axioms dotList_append_zeros coord_pad portDefect_pad adjRows_shift_rejects
  adjRows_chain_rejects batch_rejects groupComps_length group_defect_rejects group_defect_complete
  dotList_append linComb_append mle_high mle_low GHost.cubeSum_terms cubeSum_groupTerms
  GHost.evalMle_terms evalMle_groupTerms groupTerms_valid group_check_sound tooth_group_holds tooth_group_second_host_breaks

end PanZk.Zkvm.PortChecks

/-! ## 8. The group's lane batch: ONE linear claim on the segment

After the group's shift check every value it ends with that is read on the group's own segment
(each host's `en~(π, ρ)` and `P~(π, ρ)`, a record's `N~(ρ)` and a chain host's `E~(ρ)`) is a
linear claim on that segment: the sum over the lanes `u` of a *lane weight* `W(ρ, u)` times a
*gather* `L` of lane `u`'s words. The lane weights are `S_s(ρ, u)` (`s = 0` is `eq(ρ, u)`, the
host's own lane; `s ≥ 1` the record `s` lanes on, `succ_sum`/`shift_sum`) and `[u = r]` (one row
`r`). `AdjacentLinkCo` batches them by powers of one `β`, runs the lane sum-check over the lane
variables and hands its reduced claim to ONE word batch over the lane's bit and word variables at
the lane point `ρ₂`, whose weight is `Σ_i β^i W_i~(ρ, ρ₂) L_i`: one degree-2 sum-check of one batch
of linear claims on the segment, lane variables first. It is
`Dsig.Spine.LinearBatch.linear_batch_sound_evals` with those weights:

* `LaneW.mle_table`: the lane weight's extension at `ρ₂` is what the receiver evaluates:
  `shiftEval s ρ ρ₂` (the Rust `shift_eval`; `shiftEval_zero`: at `s = 0` it is `eq(ρ, ρ₂)`, the
  Rust `eq_eval`), or `eqAt ρ₂ r` (`eq_at_index`).
* `LaneClaim.mle_weight`: the weight `W(lane bits) · L(word and bit bits)` on the segment (lane
  variables first) has the extension `W~(ρ, ρ₂) · L~(x)` at `ρ₂ ++ x`.
* `adjacent_lane_batch_sound`: if some value the shift check ended with is not its linear claim's
  true value, the coins `(β, (ρ₂, x))` on which the receiver accepts the lane and word rounds and
  the segment's value at the final point is the one the prover sends number at most
  `((K - 1) |S| + |S| · 2 (m + k)) · |S|^(m + k) / |S|`, `K` the values, `k` the lane's bit and word
  variables. The gathers' evaluators are the pointer link's (`hL`). -/

namespace PanZk.Zkvm.PortChecks.LaneBatch

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.LinearBatch Dsig.Crypto.RingSwitchSubfield
open Dsig.Piop.Twist hiding mle
open CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem lsbBits_eq_bitsOf : ∀ (n y : Nat), lsbBits n y = bitsOf n y
  | 0, _ => rfl
  | n + 1, y => by
    simp only [lsbBits, bitsOf, lsbBits_eq_bitsOf n (y / 2)]
    by_cases h : y % 2 = 1 <;> simp [h]

omit [DecidableEq R] in
/-- At `s = 0` the carry automaton is `eq`: the Rust `eq_eval` of the host's own lane. -/
theorem shiftW_zero : ∀ (x y : List R), x.length = y.length → shiftW 0 x y false = eqPoints x y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: x, b :: y, h => by
    have ih := shiftW_zero x y (by simpa using h)
    show (if ((0 % 2 == 1) == false) = true then mul (eqBit a b) (shiftW (0 / 2) x y false) else _) = _
    simp only [Nat.zero_mod, Nat.zero_div]
    rw [ite_eq_left (by decide), ih]
    rfl

omit [DecidableEq R] in
theorem shiftEval_zero (x y : List R) (h : x.length = y.length) : shiftEval 0 x y = eqPoints x y := by
  unfold shiftEval
  rw [ite_eq_left (Nat.two_pow_pos _), shiftW_zero x y h]

/-- A lane weight: the record `s` lanes on (`S_s(ρ, u)`, `s = 0` the lane itself), or one row. -/
inductive LaneW where
  | shift (s : Nat)
  | row (r : Nat)

/-- The lane weight on the lane bits. -/
def LaneW.table (ρ : List R) : LaneW → List Bool → R
  | .shift s => fun bs => shiftEval s ρ (bs.map bitVal)
  | .row r => fun bs => if bitsNat bs = r then one else zero

/-- What the receiver evaluates at the lane batch's end (`LaneW::eval`). -/
def LaneW.eval (ρ ρ₂ : List R) : LaneW → R
  | .shift s => shiftEval s ρ ρ₂
  | .row r => Tiling.eqAt ρ₂ r

/-- **The receiver's lane weights are the weights' extensions.** -/
theorem LaneW.mle_table (w : LaneW) (ρ ρ₂ : List R) (h : ρ.length = ρ₂.length) :
    mle ρ₂ (w.table ρ) = w.eval ρ ρ₂ := by
  cases w with
  | row r => exact Tiling.mle_eqInd ρ₂ r
  | shift s =>
    show mle ρ₂ (fun bs => shiftEval s ρ (bs.map bitVal)) = shiftEval s ρ ρ₂
    rw [mle_eq_twist]
    unfold shiftEval
    by_cases hs : s < 2 ^ ρ.length
    · simp only [hs, ite_true, lsbBits_eq_bitsOf, ← h]
      exact mle_shiftTab s false ρ ρ₂ h
    · simp only [hs, ite_false]
      exact Twist.mle_const zero ρ₂

/-- A value of the lane batch: its lane weight, its gather `L` over a lane's `k` bit and word
variables with the receiver's evaluator `evL`, and the value the shift check ended with. -/
structure LaneClaim (R : Type) where
  w : LaneW
  L : List Bool → R
  evL : List R → R
  v : R

/-- Its linear claim on the segment, lane variables first (`W(ρ, lane) · L(word, bit)`), with the
receiver's evaluator `W~(ρ, ρ₂) · L~(x)` at `ρ₂ ++ x`. -/
def LaneClaim.toW (ρ : List R) (m : Nat) (c : LaneClaim R) : WClaim R × (List R → R) :=
  (⟨fun bs => mul (c.w.table ρ (bs.take m)) (c.L (bs.drop m)), c.v⟩,
    fun pt => mul (c.w.eval ρ (pt.take m)) (c.evL (pt.drop m)))

/-- **The segment weight's extension is the receiver's product.** -/
theorem LaneClaim.mle_weight (ρ : List R) (m k : Nat) (hρ : ρ.length = m) (c : LaneClaim R)
    (hL : ∀ x : List R, x.length = k → mle x c.L = c.evL x) (pt : List R) (hpt : pt.length = m + k) :
    mle pt (c.toW ρ m).1.w = (c.toW ρ m).2 pt := by
  show mle pt (fun bs => mul (c.w.table ρ (bs.take m)) (c.L (bs.drop m)))
    = mul (c.w.eval ρ (pt.take m)) (c.evL (pt.drop m))
  have hlo : (pt.take m).length = m := by rw [List.length_take]; omega
  have hhi : (pt.drop m).length = k := by rw [List.length_drop]; omega
  have hsplit : ∀ f : List Bool → R, mle pt f = mle (pt.take m ++ pt.drop m) f := fun f => by
    rw [List.take_append_drop]
  rw [hsplit, mle_append_split]
  rw [mle_congr_len (pt.take m) _ (fun bsLo => mul (c.w.table ρ bsLo) (mle (pt.drop m) c.L)) (fun bsLo hbs => by
    rw [hlo] at hbs
    have h1 : ∀ bsHi : List Bool, (bsLo ++ bsHi).take m = bsLo := fun bsHi => List.take_left' hbs
    have h2 : ∀ bsHi : List Bool, (bsLo ++ bsHi).drop m = bsHi := fun bsHi => List.drop_left' hbs
    simp only [h1, h2]
    exact mle_mul_left_fn _ (pt.drop m) c.L)]
  rw [Tiling.mle_mul_right_fn, LaneW.mle_table c.w ρ (pt.take m) (by rw [hρ, hlo]), hL _ hhi]

/-- **Soundness of the group's lane batch** (ONE lane sum-check and ONE word batch on the
segment). If some value the group's shift check ended with is not its linear claim's true value
on the segment `seg` (lane variables first), the coins `(β, (ρ₂, x))` on which the receiver
accepts the `m + k` rounds and the segment's value at `ρ₂ ++ x` is the one the prover sends number
at most `((K - 1) |S| + |S| · 2 (m + k)) · |S|^(m + k) / |S|`. -/
theorem adjacent_lane_batch_sound (S : List R) (hS : S.Nodup) (m k : Nat) (ρ : List R)
    (hρ : ρ.length = m) (seg : List Bool → R) (claims : List (LaneClaim R))
    (hL : ∀ c ∈ claims, ∀ x : List R, x.length = k → mle x c.L = c.evL x)
    (hfalse : ∃ c ∈ claims, ¬ (c.toW ρ m).1.Holds (m + k) seg)
    (P : R → List R → UniPoly R) (e : R → List R → R) :
    ((coinPairs S (tuples S (m + k))).filter (fun p =>
        accepts pw ((claims.map (LaneClaim.toW ρ m)).map Prod.fst) P e
          (fun g pt => comb (pw g) ((claims.map (LaneClaim.toW ρ m)).map fun c => c.2 pt)) p.1 p.2
        && decide (mle p.2 seg = e p.1 p.2))).length * S.length
      ≤ ((claims.length - 1) * S.length + S.length * ((m + k) * 2)) * S.length ^ (m + k) := by
  refine linear_batch_sound_evals S S hS (m + k) seg (claims.map (LaneClaim.toW ρ m)) pw
    (claims.length - 1)
    (fun a b ha hb => by
      rw [List.length_map] at ha hb
      exact powers_bat S hS claims.length a b ha hb)
    (fun c hc pt hpt => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact LaneClaim.mle_weight ρ m k hρ c' (hL c' hc') pt hpt)
    (by
      obtain ⟨c, hc, hb⟩ := hfalse
      exact ⟨c.toW ρ m, List.mem_map.mpr ⟨c, hc, rfl⟩, hb⟩) P e

#assert_std_axioms lsbBits_eq_bitsOf shiftW_zero shiftEval_zero LaneW.mle_table LaneClaim.mle_weight
  adjacent_lane_batch_sound

end PanZk.Zkvm.PortChecks.LaneBatch
