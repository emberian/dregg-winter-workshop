-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistMultilinear
import Dsig.Crypto.DovetailBitLift
import Dsig.Emit.MlDsa.KeccakBits
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Crypto.BinaryGkrDovetail` — the binary-field half of a Dovetail ML-DSA aggregate

A batch of `2^m` Keccak-f[1600] permutations whose inputs and outputs are bits of one committed
table `H` (record `i` holds instance `i`'s cells at `y + 2^Y i`) or public bits of the statement.
The verifier, over any integral domain `F` of characteristic two (in Rust `BinExt =
GF(2^64)[Y]/(Y^5+Y^2+1)`), runs:

1. **A random output point** `(ρ, r_row)` (`m + 11` challenges) and the prover's value `v_out`:
   one claim, read both as a claim on the computed output layer and on the claimed outputs.
2. **24 GKR layers** (`layerStep`, `gkrRun`), round 24's constant first (`keccakRCgkr`).  A layer
   claim is `Σ_i eq(pt, i) Σ_row w(row) V(i + 2^m row) = v` (`LClaim`, `holds`; instance variables
   low, rows `1600 … 2047` zero).  Over characteristic two a round is
   `E₀ + E₂ + E₁·E₂ + rc` of three `F`-linear side maps (`roundB_embed`, `bitVal_eB` against
   `roundB` of `Dsig.Emit.MlDsa.KeccakBits`).  The verifier subtracts `Σ_row w(row) rc(row)`, runs
   one sum-check over all `m + 11` variables, instance variables first, of
   `eq(pt, ·) w(·) (E₀ + E₂ + E₁E₂)` (round degree 3), receives the three side values, checks
   `eq(pt, rs_inst) · w̃(rs_row) · (e₀ + e₂ + e₁e₂)` and batches them with `β` into the next claim
   with weights `Σ_k β^k Eₖᵀ eq(rs_row, ·)` (`wnextK`, the Rust `Row::Folded`).  This is Thaler's
   data-parallel GKR for the round.  The Rust layer packs 16 instances by a reverse
   multiplication-friendly embedding inside the instance sum-check and sends the eq-factored
   (degree 2) instance messages; neither is modelled here: the theorem is about the unpacked
   protocol with degree-3 messages.
3. **The claim reduction** (`crRun`): the output claim and the GKR's input claim, each moved to
   `Σ_t eq(ρⱼ, t) Σ_y Gⱼ(y) H(y, t) = θⱼ` with public bits on the right-hand side
   (`wsum_stateOf`: a state bit is a cell `slot row = some y` or a public bit
   `slot row = none`, for inputs and outputs alike), batched by `λ`; a degree-2 sum-check over
   the record variables, the prover's `(a₁, a₂)`, `γ`, a degree-2 sum-check over the cell
   variables, and the single output claim `H̃(ys ++ τ) = v_h`.
4. **Transport** along an injective ring hom `ψ : F → K φ = GF(2)[X]/(φ)` (`transport_claim`,
   `transport_false`) and **the lift** of `Dsig.Crypto.DovetailBitLift.lift_sound`
   (`lift_stage_count`, `liftAccept`).

The challenges are counted, not hashed: Fiat-Shamir is outside the model, every prover message
is an arbitrary function of the challenges before it (`Prover`), and the verifier evaluates the
public tables' extensions (`eqPoly`, `w̃`, `G̃ⱼ`) as functions, not by the Rust closed forms.

**Soundness** (`binary_dovetail_sound`): if some instance's output is not `keccakF` of its input,
the pairs `(cs, ξ) ∈ S^(26m + Y + 301) × SE` on which every stage accepts are at most a
`(75m + 2Y + 853)/|S| + k(d-1)/|SE|` fraction.  Per stage: the output point `(m + 11)/|S|`
(`top_count`), each layer `(3(m + 11) + 2)/|S|` (`layer_sound`), the claim reduction
`(2m + 2Y + 2)/|S|` (`crRun_sound`), the lift `k(d-1)/|SE|`.  Stages compose by `seq_count`
(the stage form of round-by-round counting) and `gkr_sound`.  `layer_complete` and
`cr_complete` are the honest prover's identities; `tooth_chi_needs_linear_term` and
`tooth_claim_reduction_needs_lambda` are the falsifiers; `gf2_const_hom` instantiates the
transport hypotheses.
-/

namespace Dsig.Crypto.BinaryGkrDovetail

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Sums, `eq` tables and multilinear extensions -/

section Prelim

variable {F : Type} [LawfulCommRing F]

theorem sumTo_add (f g : Nat → F) : ∀ n,
    sumTo (fun i => add (f i) (g i)) n = add (sumTo f n) (sumTo g n)
  | 0 => (add_zero zero).symm
  | n + 1 => by
    show add (sumTo _ n) (add (f n) (g n)) = add (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_add f g n]
    field_alg

theorem sumTo_mul_left (c : F) (f : Nat → F) : ∀ n,
    sumTo (fun i => mul c (f i)) n = mul c (sumTo f n)
  | 0 => (mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (f n)) = mul c (add (sumTo f n) (f n))
    rw [sumTo_mul_left c f n, left_distrib]

theorem sumTo_mul_right (c : F) (f : Nat → F) (n : Nat) :
    sumTo (fun i => mul (f i) c) n = mul (sumTo f n) c := by
  rw [mul_comm, ← sumTo_mul_left]
  exact sumTo_congr n (fun i _ => mul_comm _ _)

theorem sumTo_zero_fun (n : Nat) : sumTo (fun _ => (zero : F)) n = zero :=
  sumTo_eq_zero n (fun _ _ => rfl)

theorem sumTo_split (f : Nat → F) (a : Nat) : ∀ b,
    sumTo f (a + b) = add (sumTo f a) (sumTo (fun i => f (a + i)) b)
  | 0 => (add_zero _).symm
  | b + 1 => by
    show add (sumTo f (a + b)) (f (a + b)) = add (sumTo f a) (add (sumTo _ b) (f (a + b)))
    rw [sumTo_split f a b, add_assoc]

/-- A sum over `a · b` indices as a double sum, the inner index the low part. -/
theorem sumTo_mul_split (f : Nat → F) (a : Nat) : ∀ b,
    sumTo f (a * b) = sumTo (fun k => sumTo (fun j => f (j + a * k)) a) b
  | 0 => by rw [Nat.mul_zero]; rfl
  | b + 1 => by
    rw [Nat.mul_succ, sumTo_split, sumTo_mul_split f a b]
    show _ = add _ _
    congr 1
    exact sumTo_congr a (fun j _ => by rw [Nat.add_comm])

theorem sumTo_comm (f : Nat → Nat → F) (b : Nat) : ∀ a,
    sumTo (fun i => sumTo (fun j => f i j) b) a = sumTo (fun j => sumTo (fun i => f i j) a) b
  | 0 => (sumTo_zero_fun b).symm
  | a + 1 => by
    show add (sumTo _ a) (sumTo _ b) = sumTo (fun j => add (sumTo (fun i => f i j) a) (f a j)) b
    rw [sumTo_comm f b a, sumTo_add]

/-- A sum with a single surviving term. -/
theorem sumTo_ite_single (g : Nat → F) (k : Nat) : ∀ n, k < n →
    sumTo (fun j => if k = j then g j else zero) n = g k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show add (sumTo _ n) (if k = n then g n else zero) = g k
    by_cases hk : k = n
    · subst hk
      rw [sumTo_eq_zero k (fun j hj => ite_eq_right (by omega)), ite_eq_left rfl, zero_add]
    · rw [sumTo_ite_single g k n (by omega), ite_eq_right hk, add_zero]

/-- `eq(rs, j)`: the multilinear `eq` polynomial at the Boolean point with little-endian index
`j` (zero past `2^|rs|`). -/
def eqTab : List F → Nat → F
  | [], j => if j = 0 then one else zero
  | r :: rs, j => mul (if j % 2 = 0 then sub one r else r) (eqTab rs (j / 2))

theorem eqTab_two_mul (r : F) (rs : List F) (j : Nat) :
    eqTab (r :: rs) (2 * j) = mul (sub one r) (eqTab rs j) := by
  show mul (if (2 * j) % 2 = 0 then sub one r else r) (eqTab rs (2 * j / 2)) = _
  rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]

theorem eqTab_two_mul_add_one (r : F) (rs : List F) (j : Nat) :
    eqTab (r :: rs) (2 * j + 1) = mul r (eqTab rs j) := by
  show mul (if (2 * j + 1) % 2 = 0 then sub one r else r) (eqTab rs ((2 * j + 1) / 2)) = _
  rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

theorem two_pow_succ' (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- **The multilinear extension is the `eq`-weighted sum of the table.** -/
theorem mle_eq_sum : ∀ (rs : List F) (v : Nat → F),
    mle v rs = sumTo (fun j => mul (eqTab rs j) (v j)) (2 ^ rs.length)
  | [], v => by
    show v 0 = add zero (mul (if (0 : Nat) = 0 then one else zero) (v 0))
    rw [ite_eq_left rfl, one_mul, zero_add]
  | r :: rs, v => by
    show mle (foldLow v r) rs = _
    rw [mle_eq_sum rs (foldLow v r), List.length_cons, two_pow_succ', sumTo_double]
    simp only [eqTab_two_mul, eqTab_two_mul_add_one]
    rw [← sumTo_add]
    refine sumTo_congr _ (fun j _ => ?_)
    unfold foldLow
    field_alg

theorem sumTo_eqTab : ∀ rs : List F, sumTo (eqTab rs) (2 ^ rs.length) = one
  | [] => by
    show add zero (if (0 : Nat) = 0 then one else zero) = one
    rw [ite_eq_left rfl, zero_add]
  | r :: rs => by
    rw [List.length_cons, two_pow_succ', sumTo_double]
    simp only [eqTab_two_mul, eqTab_two_mul_add_one]
    rw [sumTo_mul_left, sumTo_mul_left, sumTo_eqTab rs]
    field_alg

theorem eqTab_append : ∀ (a b : List F) (j k : Nat), j < 2 ^ a.length →
    eqTab (a ++ b) (j + 2 ^ a.length * k) = mul (eqTab a j) (eqTab b k)
  | [], b, j, k, hj => by
    have : j = 0 := by simp at hj; omega
    subst this
    show eqTab b (0 + 1 * k) = mul (if (0 : Nat) = 0 then one else zero) (eqTab b k)
    rw [ite_eq_left rfl, one_mul, Nat.zero_add, Nat.one_mul]
  | r :: a, b, j, k, hj => by
    rw [List.length_cons] at hj ⊢
    show mul (if (j + 2 ^ (a.length + 1) * k) % 2 = 0 then sub one r else r)
        (eqTab (a ++ b) ((j + 2 ^ (a.length + 1) * k) / 2))
      = mul (mul (if j % 2 = 0 then sub one r else r) (eqTab a (j / 2))) (eqTab b k)
    have hp : 2 ^ (a.length + 1) * k = 2 * (2 ^ a.length * k) := by
      rw [two_pow_succ', Nat.mul_assoc]
    have e1 : (j + 2 ^ (a.length + 1) * k) % 2 = j % 2 := by rw [hp]; omega
    have e2 : (j + 2 ^ (a.length + 1) * k) / 2 = j / 2 + 2 ^ a.length * k := by rw [hp]; omega
    have hj2 : j / 2 < 2 ^ a.length := by rw [two_pow_succ'] at hj; omega
    rw [e1, e2, eqTab_append a b (j / 2) k hj2, mul_assoc]

theorem mle_add (f g : Nat → F) (rs : List F) :
    mle (fun j => add (f j) (g j)) rs = add (mle f rs) (mle g rs) := by
  rw [mle_eq_sum, mle_eq_sum, mle_eq_sum, ← sumTo_add]
  exact sumTo_congr _ (fun j _ => left_distrib _ _ _)

theorem mle_scale (c : F) (f : Nat → F) (rs : List F) :
    mle (fun j => mul c (f j)) rs = mul c (mle f rs) := by
  rw [mle_eq_sum, mle_eq_sum, ← sumTo_mul_left]
  exact sumTo_congr _ (fun j _ => by field_alg)

theorem mle_sub (f g : Nat → F) (rs : List F) :
    mle (fun j => sub (f j) (g j)) rs = sub (mle f rs) (mle g rs) := by
  have h := mle_add f (fun j => mul (neg one) (g j)) rs
  rw [mle_scale] at h
  have e : (fun j => sub (f j) (g j)) = (fun j => add (f j) (mul (neg one) (g j))) := by
    funext j; field_alg
  rw [e, h]
  field_alg

theorem mle_sumTo (f : Nat → Nat → F) (rs : List F) : ∀ n,
    mle (fun j => sumTo (fun y => f y j) n) rs = sumTo (fun y => mle (f y) rs) n
  | 0 => by
    rw [mle_eq_sum]
    show _ = zero
    exact sumTo_eq_zero _ (fun j _ => mul_zero _)
  | n + 1 => by
    show mle (fun j => add (sumTo (fun y => f y j) n) (f n j)) rs = add (sumTo _ n) (mle (f n) rs)
    rw [mle_add, mle_sumTo f rs n]

/-- A table that ignores its high variables: its extension reads only the low challenges. -/
theorem mle_low (v : Nat → F) (a b : List F) (hv : ∀ j k, j < 2 ^ a.length → v (j + 2 ^ a.length * k) = v j) :
    mle v (a ++ b) = mle v a := by
  rw [mle_eq_sum, mle_eq_sum, List.length_append, Nat.pow_add, sumTo_mul_split]
  have : ∀ k, sumTo (fun j => mul (eqTab (a ++ b) (j + 2 ^ a.length * k)) (v (j + 2 ^ a.length * k)))
      (2 ^ a.length) = mul (eqTab b k) (sumTo (fun j => mul (eqTab a j) (v j)) (2 ^ a.length)) := by
    intro k
    rw [← sumTo_mul_left]
    refine sumTo_congr _ (fun j hj => ?_)
    rw [eqTab_append a b j k hj, hv j k hj]
    field_alg
  rw [sumTo_congr _ (fun k _ => this k), sumTo_mul_right, sumTo_eqTab, one_mul]

/-- A table that ignores its low variables: its extension reads only the high challenges. -/
theorem mle_high (v : Nat → F) (a b : List F)
    (hv : ∀ j k, j < 2 ^ a.length → v (j + 2 ^ a.length * k) = v (2 ^ a.length * k)) :
    mle v (a ++ b) = mle (fun k => v (2 ^ a.length * k)) b := by
  rw [mle_eq_sum, mle_eq_sum, List.length_append, Nat.pow_add, sumTo_mul_split]
  refine sumTo_congr _ (fun k _ => ?_)
  have : sumTo (fun j => mul (eqTab (a ++ b) (j + 2 ^ a.length * k)) (v (j + 2 ^ a.length * k)))
      (2 ^ a.length) = mul (sumTo (eqTab a) (2 ^ a.length)) (mul (eqTab b k) (v (2 ^ a.length * k))) := by
    rw [← sumTo_mul_right]
    refine sumTo_congr _ (fun j hj => ?_)
    rw [eqTab_append a b j k hj, hv j k hj]
    field_alg
  rw [this, sumTo_eqTab, one_mul]

/-- The extension of a table on `|a| + |b|` variables as a double sum. -/
theorem mle_append_sum (v : Nat → F) (a b : List F) :
    mle v (a ++ b) = sumTo (fun k => mul (eqTab b k)
      (sumTo (fun j => mul (eqTab a j) (v (j + 2 ^ a.length * k))) (2 ^ a.length))) (2 ^ b.length) := by
  rw [mle_eq_sum, List.length_append, Nat.pow_add, sumTo_mul_split]
  refine sumTo_congr _ (fun k _ => ?_)
  rw [← sumTo_mul_left]
  refine sumTo_congr _ (fun j hj => ?_)
  rw [eqTab_append a b j k hj]
  field_alg

end Prelim

/-! ## 2. Counting challenge tuples stage by stage -/

section Count

variable {α : Type}

/-- `Σ_{q ∈ S^n} f (pref ++ q)`: `f` summed over the continuations of `pref` by `n` challenges. -/
def cntR (S : List α) (f : List α → Nat) (pref : List α) : Nat → Nat
  | 0 => f pref
  | n + 1 => (S.map fun r => cntR S f (pref ++ [r]) n).sum

theorem sum_map_le_sum_map (S : List α) (a b : α → Nat) (h : ∀ r, r ∈ S → a r ≤ b r) :
    (S.map a).sum ≤ (S.map b).sum := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons x S ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun r hr => h r (List.mem_cons_of_mem x hr)))

theorem sum_map_add' (S : List α) (a b : α → Nat) :
    (S.map fun r => a r + b r).sum = (S.map a).sum + (S.map b).sum := by
  induction S with
  | nil => rfl
  | cons x S ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_right' (S : List α) (a : α → Nat) (c : Nat) :
    (S.map fun r => a r * c).sum = (S.map a).sum * c := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem cntR_congr (S : List α) (f g : List α → Nat) : ∀ (n : Nat) (pref : List α),
    (∀ q : List α, q.length = n → f (pref ++ q) = g (pref ++ q)) → cntR S f pref n = cntR S g pref n
  | 0, pref, h => by show f pref = g pref; simpa using h [] rfl
  | n + 1, pref, h => by
    show (S.map _).sum = (S.map _).sum
    congr 1
    refine List.map_congr_left (fun r _ => cntR_congr S f g n (pref ++ [r]) (fun q hq => ?_))
    have := h (r :: q) (by simp [hq])
    simpa using this

theorem cntR_mono (S : List α) (f g : List α → Nat) : ∀ (n : Nat) (pref : List α),
    (∀ q : List α, q.length = n → f (pref ++ q) ≤ g (pref ++ q)) → cntR S f pref n ≤ cntR S g pref n
  | 0, pref, h => by show f pref ≤ g pref; simpa using h [] rfl
  | n + 1, pref, h => by
    refine sum_map_le_sum_map S _ _ (fun r _ => cntR_mono S f g n (pref ++ [r]) (fun q hq => ?_))
    have := h (r :: q) (by simp [hq])
    simpa using this

theorem cntR_add (S : List α) (f g : List α → Nat) : ∀ (n : Nat) (pref : List α),
    cntR S (fun p => f p + g p) pref n = cntR S f pref n + cntR S g pref n
  | 0, _ => rfl
  | n + 1, pref => by
    show (S.map _).sum = (S.map _).sum + (S.map _).sum
    rw [← sum_map_add']
    congr 1
    exact List.map_congr_left (fun r _ => cntR_add S f g n (pref ++ [r]))

theorem cntR_mul_right (S : List α) (f : List α → Nat) (c : Nat) : ∀ (n : Nat) (pref : List α),
    cntR S (fun p => f p * c) pref n = cntR S f pref n * c
  | 0, _ => rfl
  | n + 1, pref => by
    show (S.map _).sum = (S.map _).sum * c
    rw [← sum_map_mul_right']
    congr 1
    exact List.map_congr_left (fun r _ => cntR_mul_right S f c n (pref ++ [r]))

theorem cntR_const (S : List α) (c : Nat) : ∀ (n : Nat) (pref : List α),
    cntR S (fun _ => c) pref n = c * S.length ^ n
  | 0, _ => by simp [cntR]
  | n + 1, pref => by
    show (S.map _).sum = _
    rw [List.map_congr_left (fun r _ => cntR_const S c n (pref ++ [r])),
      Dsig.Crypto.DovetailBitLift.sum_map_const, Nat.pow_succ]
    rw [Nat.mul_comm S.length, Nat.mul_assoc]

theorem cntR_le_const (S : List α) (f : List α → Nat) (c n : Nat) (pref : List α)
    (h : ∀ q : List α, q.length = n → f (pref ++ q) ≤ c) : cntR S f pref n ≤ c * S.length ^ n := by
  rw [← cntR_const S c n pref]
  exact cntR_mono S _ _ n pref h

/-- Counting over `a + b` challenges is counting over `a`, then over the remaining `b`. -/
theorem cntR_append_len (S : List α) (f : List α → Nat) : ∀ (a b : Nat) (pref : List α),
    cntR S f pref (a + b) = cntR S (fun p => cntR S f p b) pref a
  | 0, b, pref => by rw [Nat.zero_add]; rfl
  | a + 1, b, pref => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (S.map _).sum = (S.map _).sum
    congr 1
    exact List.map_congr_left (fun r _ => cntR_append_len S f a b (pref ++ [r]))

theorem cntR_shift (S : List α) : ∀ (n : Nat) (f : List α → Nat) (pref : List α),
    cntR S f pref n = cntR S (fun q => f (pref ++ q)) [] n
  | 0, f, pref => by simp [cntR]
  | n + 1, f, pref => by
    show (S.map _).sum = (S.map _).sum
    congr 1
    refine List.map_congr_left (fun r _ => ?_)
    rw [cntR_shift S n f (pref ++ [r]), cntR_shift S n (fun q => f (pref ++ q)) ([] ++ [r])]
    exact cntR_congr S _ _ n [] (fun q _ => by simp)

theorem countLive_eq_cntR (S : List α) (live : List α → Bool) : ∀ (n : Nat) (pref : List α),
    countLive S live pref n = cntR S (fun p => if live p then 1 else 0) pref n
  | 0, _ => rfl
  | n + 1, pref => by
    show (S.map _).sum = (S.map _).sum
    congr 1
    exact List.map_congr_left (fun r _ => countLive_eq_cntR S live n (pref ++ [r]))

/-- The number of tuples of `S^n` with property `live`, as a count. -/
theorem filter_length_eq_cntR (S : List α) (live : List α → Bool) (n : Nat) :
    ((tuples S n).filter live).length = cntR S (fun p => if live p then 1 else 0) [] n := by
  rw [← countLive_eq_cntR, countLive_eq_filter_length]
  simp

/-- **Sequential composition of stages.**  Over `a` challenges a stage reaches a live state on at
most an `e₁ / |S|` fraction; from every continuation, what follows counts at most `|S|^b · M`,
and from a dead one at most `(e₂ |S|^b M + |S|^b D) / |S|`.  Then the whole counts at most
`((e₁ + e₂) |S|^(a+b) M + |S|^(a+b) D) / |S|`. -/
theorem seq_count (S : List α) (live : List α → Bool) (g : List α → Nat) (pref : List α)
    (a b e₁ e₂ M D : Nat)
    (h₁ : cntR S (fun p => if live p then 1 else 0) pref a * S.length ≤ e₁ * S.length ^ a)
    (hg : ∀ q : List α, q.length = a → g (pref ++ q) ≤ S.length ^ b * M)
    (hg' : ∀ q : List α, q.length = a → live (pref ++ q) = false →
      g (pref ++ q) * S.length ≤ e₂ * S.length ^ b * M + S.length ^ b * D) :
    cntR S g pref a * S.length ≤ (e₁ + e₂) * S.length ^ (a + b) * M + S.length ^ (a + b) * D := by
  have hsplit : cntR S g pref a ≤ cntR S (fun p => (if live p then 1 else 0) * (S.length ^ b * M)
      + (if live p then 0 else g p)) pref a := by
    refine cntR_mono S _ _ a pref (fun q hq => ?_)
    cases hl : live (pref ++ q)
    · simp
    · simpa using hg q hq
  rw [cntR_add, cntR_mul_right] at hsplit
  have hdead : cntR S (fun p => (if live p then 0 else g p) * S.length) pref a
      ≤ (e₂ * S.length ^ b * M + S.length ^ b * D) * S.length ^ a := by
    refine cntR_le_const S _ _ a pref (fun q hq => ?_)
    cases hl : live (pref ++ q)
    · simpa using hg' q hq hl
    · simp
  rw [cntR_mul_right] at hdead
  have h₁' := Nat.mul_le_mul_right (S.length ^ b * M) h₁
  have key : cntR S g pref a * S.length ≤
      cntR S (fun p => if live p then 1 else 0) pref a * S.length * (S.length ^ b * M)
      + (e₂ * S.length ^ b * M + S.length ^ b * D) * S.length ^ a := by
    have := Nat.mul_le_mul_right S.length hsplit
    rw [Nat.add_mul] at this
    refine Nat.le_trans this (Nat.add_le_add (Nat.le_of_eq ?_) hdead)
    rw [Nat.mul_assoc, Nat.mul_comm (S.length ^ b * M) S.length, ← Nat.mul_assoc]
  refine Nat.le_trans key (Nat.le_trans (Nat.add_le_add_right h₁' _) (Nat.le_of_eq ?_))
  rw [Nat.pow_add]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

/-- A stage after which every state is dead. -/
theorem dead_count (S : List α) (g : List α → Nat) (pref : List α) (a X : Nat)
    (hg : ∀ q : List α, q.length = a → g (pref ++ q) * S.length ≤ X) :
    cntR S g pref a * S.length ≤ S.length ^ a * X := by
  rw [← cntR_mul_right]
  refine Nat.le_trans (cntR_le_const S _ X a pref hg) (Nat.le_of_eq (Nat.mul_comm _ _))

theorem cntR_ind_le (S : List α) (live : List α → Bool) (n : Nat) (pref : List α) :
    cntR S (fun p => if live p then 1 else 0) pref n ≤ S.length ^ n := by
  have := cntR_le_const S (fun p => if live p then 1 else 0) 1 n pref
    (fun q _ => by cases live (pref ++ q) <;> simp)
  simpa using this

end Count

open Dsig.Emit.MlDsa

/-! ## 3. The round as linear sides and one quadratic gate -/

section Chi

variable {F : Type} [LawfulCommRing F]

theorem add_self_of_char2 (h2 : add (one : F) one = zero) (a : F) : add a a = zero := by
  have : add a a = mul (add one one) a := by field_alg
  rw [this, h2, zero_mul]

theorem bitVal_xor (h2 : add (one : F) one = zero) (a b : Bool) :
    (bitVal (a ^^ b) : F) = add (bitVal a) (bitVal b) := by
  cases a <;> cases b <;> simp [bitVal, h2, add_zero, zero_add]

/-- **Chi in characteristic two.** `a ⊕ (¬b ∧ c) = a + c + b·c` on Boolean values. -/
theorem chi_embed (h2 : add (one : F) one = zero) (a b c : Bool) :
    (bitVal (a ^^ (!b && c)) : F) = add (add (bitVal a) (bitVal c)) (mul (bitVal b) (bitVal c)) := by
  cases a <;> cases b <;> cases c <;>
    simp [bitVal, h2, add_zero, zero_add, mul_one, mul_zero]

/-- The lane read by chi input `k ∈ {0, 1, 2}` of destination lane `i`: offset `k` in its row. -/
def sideIdx (k i : Nat) : Nat := (i + k) % 5 + 5 * (i / 5)

/-- Chi input `k` of output bit `n`: bit `n mod 64` of lane `sideIdx k (n / 64)` after theta, rho
and pi. -/
def sideBit (f : Nat → Bool) (k n : Nat) : Bool := eB f (sideIdx k (n / 64)) (n % 64)

/-- The round constant's bit at position `n` (lane 0 only). -/
def rcBit (rc : UInt64) (n : Nat) : Bool := decide (n / 64 = 0) && rc.toNat.testBit (n % 64)

/-- **The embedded round.** Over a ring of characteristic two, each output bit of
`roundB f rc` is `E₀ + E₂ + E₁·E₂ + rc` of the three chi inputs, all read through `bitVal`. -/
theorem roundB_embed (h2 : add (one : F) one = zero) (f : Nat → Bool) (rc : UInt64) (n : Nat) :
    (bitVal (roundB f rc n) : F) =
      add (add (add (bitVal (sideBit f 0 n)) (bitVal (sideBit f 2 n)))
        (mul (bitVal (sideBit f 1 n)) (bitVal (sideBit f 2 n)))) (bitVal (rcBit rc n)) := by
  have e0 : sideIdx 0 (n / 64) = n / 64 := by unfold sideIdx; omega
  unfold sideBit
  rw [e0]
  unfold roundB rcBit
  simp only []
  by_cases h : n / 64 = 0
  · rw [ite_eq_left h, bitVal_xor h2, chi_embed h2]
    simp only [h, decide_true, Bool.true_and]
    rfl
  · rw [ite_eq_right h, chi_embed h2]
    simp only [h, decide_false, Bool.false_and]
    show _ = add _ zero
    rw [add_zero]
    rfl

/-- The eleven input bits whose parity is bit `z` of lane `i` after theta, rho and pi. -/
def srcs (i z : Nat) : List Nat :=
  [kn (piSrc i) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 4) % 5) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 4) % 5 + 5) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 4) % 5 + 10) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 4) % 5 + 15) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 4) % 5 + 20) (rhoSrc (piSrc i) z),
   kn ((piSrc i % 5 + 1) % 5) ((rhoSrc (piSrc i) z + 63) % 64),
   kn ((piSrc i % 5 + 1) % 5 + 5) ((rhoSrc (piSrc i) z + 63) % 64),
   kn ((piSrc i % 5 + 1) % 5 + 10) ((rhoSrc (piSrc i) z + 63) % 64),
   kn ((piSrc i % 5 + 1) % 5 + 15) ((rhoSrc (piSrc i) z + 63) % 64),
   kn ((piSrc i % 5 + 1) % 5 + 20) ((rhoSrc (piSrc i) z + 63) % 64)]

theorem srcs_lt (i z : Nat) : ∀ s, s ∈ srcs i z → s < 1600 := by
  intro s hs
  simp only [srcs, List.mem_cons, List.not_mem_nil, or_false] at hs
  have hp : piSrc i < 25 := by unfold piSrc; omega
  have ht : rhoSrc (piSrc i) z < 64 := by unfold rhoSrc; omega
  rcases hs with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> unfold kn <;> omega

/-- **theta, rho, pi are linear.** In characteristic two, bit `z` of lane `i` after
theta, rho and pi is the sum of the eleven source bits `srcs i z`. -/
theorem bitVal_eB (h2 : add (one : F) one = zero) (f : Nat → Bool) (i z : Nat) :
    (bitVal (eB f i z) : F) = Dsig.Crypto.DovetailBitLift.sumR ((srcs i z).map fun s => bitVal (f s)) := by
  simp only [eB, thB, dB, parB, srcs, bitVal_xor h2, List.map_cons, List.map_nil,
    Dsig.Crypto.DovetailBitLift.sumR]
  field_alg

end Chi


/-! ## 4. Low-degree agreement and sum-check counts -/

section Agree

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

theorem sum_ind_eq_filter {α : Type} (S : List α) (p : α → Bool) :
    (S.map fun r => if p r then 1 else 0).sum = (S.filter p).length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p x <;> simp <;> omega

/-- Two different quadratics `e₀ + β(e₁ + β e₂)` and `t₀ + β(t₁ + β t₂)` agree on at most two
points of a list of distinct elements. -/
theorem horner2_agree_le (S : List F) (hS : S.Nodup) (e₀ e₁ e₂ t₀ t₁ t₂ : F)
    (hne : ¬ (e₀ = t₀ ∧ e₁ = t₁ ∧ e₂ = t₂)) :
    (S.filter fun β => decide (add e₀ (mul β (add e₁ (mul β e₂)))
      = add t₀ (mul β (add t₁ (mul β t₂))))).length ≤ 2 := by
  let p : UniPoly F := ⟨[sub e₀ t₀, sub e₁ t₁, sub e₂ t₂]⟩
  have hf : (S.filter fun β => decide (add e₀ (mul β (add e₁ (mul β e₂)))
      = add t₀ (mul β (add t₁ (mul β t₂))))) = S.filter fun β => decide (p.eval β = zero) := by
    refine List.filter_congr (fun β _ => ?_)
    have : p.eval β = sub (add e₀ (mul β (add e₁ (mul β e₂)))) (add t₀ (mul β (add t₁ (mul β t₂)))) := by
      show add (sub e₀ t₀) (mul β (add (sub e₁ t₁) (mul β (add (sub e₂ t₂) (mul β zero))))) = _
      field_alg
    rw [this]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
  rw [hf]
  refine schwartzZippel_roots_le_deg 2 p S hS (by simp [p]) ?_
  by_cases h0 : sub e₀ t₀ = zero
  · by_cases h1 : sub e₁ t₁ = zero
    · by_cases h2 : sub e₂ t₂ = zero
      · exact absurd ⟨LawfulCommRing.eq_of_sub_eq_zero h0, LawfulCommRing.eq_of_sub_eq_zero h1,
          LawfulCommRing.eq_of_sub_eq_zero h2⟩ hne
      · exact ⟨_, by simp [p], h2⟩
    · exact ⟨_, by simp [p], h1⟩
  · exact ⟨_, by simp [p], h0⟩

/-- Two different affine functions `e₀ + λ e₁` and `t₀ + λ t₁` agree on at most one point. -/
theorem lin_agree_le (S : List F) (hS : S.Nodup) (e₀ e₁ t₀ t₁ : F) (hne : ¬ (e₀ = t₀ ∧ e₁ = t₁)) :
    (S.filter fun l => decide (add e₀ (mul l e₁) = add t₀ (mul l t₁))).length ≤ 1 := by
  let p : UniPoly F := ⟨[sub e₀ t₀, sub e₁ t₁]⟩
  have hf : (S.filter fun l => decide (add e₀ (mul l e₁) = add t₀ (mul l t₁)))
      = S.filter fun l => decide (p.eval l = zero) := by
    refine List.filter_congr (fun l _ => ?_)
    have : p.eval l = sub (add e₀ (mul l e₁)) (add t₀ (mul l t₁)) := by
      show add (sub e₀ t₀) (mul l (add (sub e₁ t₁) (mul l zero))) = _
      field_alg
    rw [this]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm
  rw [hf]
  refine schwartzZippel_roots_le_deg 1 p S hS (by simp [p]) ?_
  by_cases h0 : sub e₀ t₀ = zero
  · by_cases h1 : sub e₁ t₁ = zero
    · exact absurd ⟨LawfulCommRing.eq_of_sub_eq_zero h0, LawfulCommRing.eq_of_sub_eq_zero h1⟩ hne
    · exact ⟨_, by simp [p], h1⟩
  · exact ⟨_, by simp [p], h0⟩

theorem filter_false_len {α : Type} (S : List α) (k : Nat) : (S.filter fun _ => false).length ≤ k := by
  have : S.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  rw [this]; exact Nat.zero_le _

omit [LawfulIntegralDomain F] [DecidableEq F] in
/-- A one-challenge stage whose live challenges lie in a set of at most `k` elements. -/
theorem one_step_count (S : List F) (f : List F → Nat) (pref : List F) (bad : F → Bool) (k : Nat)
    (hbad : (S.filter bad).length ≤ k) (hf : ∀ β, f (pref ++ [β]) ≤ if bad β then 1 else 0) :
    cntR S f pref 1 ≤ k := by
  show (S.map fun r => f (pref ++ [r])).sum ≤ k
  refine Nat.le_trans (sum_map_le_sum_map S _ (fun r => if bad r then 1 else 0) (fun r _ => hf r)) ?_
  rw [sum_ind_eq_filter]
  exact hbad

/-- `sumcheck_sound_terms` as a count of live challenge tuples, for a constant round degree. -/
theorem sumcheck_terms_count (S : List F) (hS : S.Nodup) (N d : Nat) (ts : List (Term F))
    (hvalid : TermsValid ts) (hD : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ d)
    (P : List F → UniPoly F) (claim : F) (hfalse : claim ≠ cubeSum ts N) :
    cntR S (fun rs => if decide (scRun P (fun _ => d) [] claim rs = some (evalMle ts rs)) then 1 else 0)
      [] N * S.length ≤ N * d * S.length ^ N := by
  have h := sumcheck_sound_terms S hS N ts hvalid (fun _ => d) hD P claim hfalse
  rw [filter_length_eq_cntR, degSum_const _ d N 0 (fun _ _ => rfl)] at h
  exact h

end Agree

/-! ## 5. One GKR layer -/

/-- A layer claim `Σ_i eq(pt, i) Σ_row w(row) · V(i + 2^m row) = v` (instance variables low). -/
structure LClaim (F : Type) where
  pt : List F
  w : Nat → F
  v : F

section Layer

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- `Σ_{row < 2^n} Σ_{i < 2^m} eq(pt, i) · w(row) · V(i + 2^m row)`. -/
def wsum (m n : Nat) (pt : List F) (w V : Nat → F) : F :=
  sumTo (fun row => sumTo (fun i => mul (mul (eqTab pt i) (w row)) (V (i + 2 ^ m * row))) (2 ^ m))
    (2 ^ n)

/-- The layer claim is true of the table `V`. -/
def holds (m n : Nat) (V : Nat → F) (c : LClaim F) : Prop := c.v = wsum m n c.pt c.w V

instance (m n : Nat) (V : Nat → F) (c : LClaim F) : Decidable (holds m n V c) :=
  inferInstanceAs (Decidable (c.v = _))

/-- `eq(ρ, τ) = Π_k (ρ_k τ_k + (1 - ρ_k)(1 - τ_k))`, the verifier's closed form. -/
def eqPoly : List F → List F → F
  | r :: rs, t :: ts => mul (add (mul r t) (mul (sub one r) (sub one t))) (eqPoly rs ts)
  | _, _ => one

omit [DecidableEq F] in
theorem mle_eqTab : ∀ (ρ τ : List F), ρ.length = τ.length → mle (eqTab ρ) τ = eqPoly ρ τ
  | [], [], _ => by
    show (if (0 : Nat) = 0 then one else zero) = one
    rw [ite_eq_left rfl]
  | r :: ρ, t :: τ, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    show mle (foldLow (eqTab (r :: ρ)) t) τ = _
    have : foldLow (eqTab (r :: ρ)) t = fun j => mul (add (mul r t) (mul (sub one r) (sub one t)))
        (eqTab ρ j) := by
      funext j
      unfold foldLow
      rw [eqTab_two_mul, eqTab_two_mul_add_one]
      field_alg
    rw [this, mle_scale, mle_eqTab ρ τ h]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The instance `eq` factor of a layer summand: depends on the low `m` variables only. -/
def eqF (m : Nat) (pt : List F) : Factor F := ⟨fun x => eqTab pt (x % 2 ^ m), fun j => decide (j < m)⟩

/-- The row weight factor: depends on the high variables only. -/
def wF (m : Nat) (w : Nat → F) : Factor F := ⟨fun x => w (x / 2 ^ m), fun j => decide (m ≤ j)⟩

theorem pow_split_ge (m i : Nat) (h : m ≤ i) : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
  rw [← Nat.pow_add]; congr 1; omega

omit [DecidableEq F] in
theorem eqF_valid (m : Nat) (pt : List F) : (eqF m pt).Valid := by
  intro i hi a b _
  have hmi : m ≤ i := by simp [eqF] at hi; omega
  show eqTab pt ((b + 2 ^ i * (2 * a)) % 2 ^ m) = eqTab pt ((b + 2 ^ i * (2 * a + 1)) % 2 ^ m)
  rw [pow_split_ge m i hmi, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

theorem div_pow_succ_eq (b c i a : Nat) (hc : b + c < 2 ^ (i + 1)) :
    (b + c + 2 ^ (i + 1) * a) / 2 ^ (i + 1) = a := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem wF_valid (m : Nat) (w : Nat → F) : (wF m w).Valid := by
  intro i hi a b hb
  have him : i < m := by simp [wF] at hi; omega
  show w ((b + 2 ^ i * (2 * a)) / 2 ^ m) = w ((b + 2 ^ i * (2 * a + 1)) / 2 ^ m)
  have hm : 2 ^ m = 2 ^ (i + 1) * 2 ^ (m - (i + 1)) := pow_split_ge (i + 1) m him
  have hp : 2 ^ (i + 1) = 2 * 2 ^ i := two_pow_succ' i
  have h2a : 2 ^ i * (2 * a) = 2 * 2 ^ i * a := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have e1 : b + 2 ^ i * (2 * a) = b + 0 + 2 ^ (i + 1) * a := by
    rw [hp, Nat.add_zero, h2a]
  have e2 : b + 2 ^ i * (2 * a + 1) = b + 2 ^ i + 2 ^ (i + 1) * a := by
    rw [hp, Nat.mul_add, Nat.mul_one, h2a]
    ac_rfl
  rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e1, e2,
    div_pow_succ_eq _ _ _ _ (by rw [hp]; omega), div_pow_succ_eq _ _ _ _ (by rw [hp]; omega)]

/-- The summand of a layer's sum-check: `eq · w · (S₀ + S₂ + S₁ S₂)`. -/
def layerTerms (m : Nat) (pt : List F) (w S0 S1 S2 : Nat → F) : List (Term F) :=
  [(one, [eqF m pt, wF m w, Factor.full S0]), (one, [eqF m pt, wF m w, Factor.full S2]),
   (one, [eqF m pt, wF m w, Factor.full S1, Factor.full S2])]

omit [DecidableEq F] in
theorem layerTerms_valid (m : Nat) (pt : List F) (w S0 S1 S2 : Nat → F) :
    TermsValid (layerTerms m pt w S0 S1 S2) := by
  intro t ht f hf
  simp only [layerTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      first | exact eqF_valid m pt | exact wF_valid m w | exact Factor.full_valid _

omit [DecidableEq F] in
theorem layerTerms_deg (m : Nat) (pt : List F) (w S0 S1 S2 : Nat → F) :
    ∀ t, t ∈ layerTerms m pt w S0 S1 S2 → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  simp only [layerTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  by_cases h : i < m
  · have h' : ¬ m ≤ i := by omega
    rcases ht with rfl | rfl | rfl <;>
      simp [termDeg, eqF, wF, Factor.full, h, h']
  · have h' : m ≤ i := by omega
    rcases ht with rfl | rfl | rfl <;>
      simp [termDeg, eqF, wF, Factor.full, h, h']

theorem mod_div_split (m i row : Nat) (hi : i < 2 ^ m) :
    (i + 2 ^ m * row) % 2 ^ m = i ∧ (i + 2 ^ m * row) / 2 ^ m = row := by
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi], ?_⟩
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hi, Nat.zero_add]

omit [DecidableEq F] in
/-- A flat sum over `2^(m+n)` indices as the layer's double sum. -/
theorem sumTo_flat (m n : Nat) (f : Nat → F) :
    sumTo f (2 ^ (m + n)) = sumTo (fun row => sumTo (fun i => f (i + 2 ^ m * row)) (2 ^ m)) (2 ^ n) := by
  rw [Nat.pow_add, sumTo_mul_split]

omit [DecidableEq F] in
theorem layer_cubeSum (m n : Nat) (pt : List F) (w S0 S1 S2 : Nat → F) :
    cubeSum (layerTerms m pt w S0 S1 S2) (m + n)
      = wsum m n pt w (fun x => add (add (S0 x) (S2 x)) (mul (S1 x) (S2 x))) := by
  unfold cubeSum wsum
  rw [sumTo_flat]
  refine sumTo_congr _ (fun row _ => sumTo_congr _ (fun i hi => ?_))
  obtain ⟨h1, h2⟩ := mod_div_split m i row hi
  simp only [layerTerms, evalTerms, prodAt, eqF, wF, Factor.full, h1, h2]
  field_alg

omit [DecidableEq F] in
theorem layer_evalMle (m : Nat) (pt : List F) (w S0 S1 S2 : Nat → F) (rs : List F) :
    evalMle (layerTerms m pt w S0 S1 S2) rs
      = mul (mul (mle (eqF m pt).tab rs) (mle (wF m w).tab rs))
          (add (add (mle S0 rs) (mle S2 rs)) (mul (mle S1 rs) (mle S2 rs))) := by
  simp only [layerTerms, evalMle, prodMle, Factor.full]
  field_alg

omit [DecidableEq F] in
theorem eqF_mle (m : Nat) (pt rs : List F) (hpt : pt.length = m) (hrs : m ≤ rs.length) :
    mle (eqF m pt).tab rs = eqPoly pt (rs.take m) := by
  have hlen : (rs.take m).length = m := by simp; omega
  rw [← List.take_append_drop m rs, mle_low _ _ _ (fun j k hj => by
    show eqTab pt ((j + 2 ^ (rs.take m).length * k) % 2 ^ m) = eqTab pt (j % 2 ^ m)
    rw [hlen, Nat.add_mul_mod_self_left])]
  rw [List.take_append_drop, ← mle_eqTab pt (rs.take m) (by rw [hpt, hlen]), mle_eq_sum, mle_eq_sum]
  refine sumTo_congr _ (fun j hj => ?_)
  rw [hlen] at hj
  show mul _ (eqTab pt (j % 2 ^ m)) = _
  rw [Nat.mod_eq_of_lt hj]

omit [DecidableEq F] in
theorem wF_mle (m : Nat) (w : Nat → F) (rs : List F) (hrs : m ≤ rs.length) :
    mle (wF m w).tab rs = mle w (rs.drop m) := by
  have hlen : (rs.take m).length = m := by simp; omega
  have h1 : mle (wF m w).tab rs = mle (wF m w).tab (rs.take m ++ rs.drop m) := by
    rw [List.take_append_drop]
  have hv : ∀ j k, j < 2 ^ (rs.take m).length →
      (wF m w).tab (j + 2 ^ (rs.take m).length * k) = (wF m w).tab (2 ^ (rs.take m).length * k) := by
    intro j k hj
    rw [hlen] at hj ⊢
    show w ((j + 2 ^ m * k) / 2 ^ m) = w (2 ^ m * k / 2 ^ m)
    rw [(mod_div_split m j k hj).2, Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]
  rw [h1, mle_high _ _ _ hv]
  congr 1
  funext k
  show w (2 ^ (rs.take m).length * k / 2 ^ m) = w k
  rw [hlen, Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]

/-- The public shift of a claim by the round constant: `Σ_row w(row) rc(row)`. -/
def shiftOf (n : Nat) (w rcT : Nat → F) : F := sumTo (fun row => mul (w row) (rcT row)) (2 ^ n)

/-- **One layer's verifier.**  With challenges `q = rs ++ [β]` (`|rs| = m + n`): subtract the
round constant's share from the claim, run the sum-check of `eq · w · (E₀ + E₂ + E₁E₂)` with
round degree 3, receive the three side values `E rs = (e₀, e₁, e₂)`, check the final value
against `eq(pt, rs_inst) · w̃(rs_row) · (e₀ + e₂ + e₁e₂)`, and batch the sides with `β` into the
next claim at `(rs_inst, wnext rs_row β)`. -/
def layerStep (m n : Nat) (rcT : Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) (c : LClaim F) (q : List F) :
    Option (LClaim F) :=
  match scRun P (fun _ => 3) [] (sub c.v (shiftOf n c.w rcT)) (q.take (m + n)) with
  | none => none
  | some fin =>
    if fin = mul (mul (eqPoly c.pt ((q.take (m + n)).take m)) (mle c.w ((q.take (m + n)).drop m)))
        (add (add (E (q.take (m + n))).1 (E (q.take (m + n))).2.2)
          (mul (E (q.take (m + n))).2.1 (E (q.take (m + n))).2.2)) then
      some ⟨(q.take (m + n)).take m, wnext ((q.take (m + n)).drop m) (q.getD (m + n) zero),
        add (E (q.take (m + n))).1 (mul (q.getD (m + n) zero)
          (add (E (q.take (m + n))).2.1 (mul (q.getD (m + n) zero) (E (q.take (m + n))).2.2)))⟩
    else none

/-- The indicator that a layer accepts and hands on a true claim about `Vn`. -/
def layerLive (m n : Nat) (rcT : Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) (c : LClaim F) (Vn : Nat → F)
    (q : List F) : Nat :=
  match layerStep m n rcT wnext P E c q with
  | none => 0
  | some c' => if holds m n Vn c' then 1 else 0

omit [DecidableEq F] in
theorem wsum_add_rc (m n : Nat) (pt : List F) (hpt : pt.length = m) (w A rcT V : Nat → F)
    (hV : ∀ i row, i < 2 ^ m → row < 2 ^ n → V (i + 2 ^ m * row) = add (A (i + 2 ^ m * row)) (rcT row)) :
    wsum m n pt w V = add (wsum m n pt w A) (shiftOf n w rcT) := by
  unfold wsum shiftOf
  rw [← sumTo_add]
  refine sumTo_congr _ (fun row hrow => ?_)
  have hrc : sumTo (fun i => mul (mul (eqTab pt i) (w row)) (rcT row)) (2 ^ m)
      = mul (w row) (rcT row) := by
    rw [sumTo_mul_right, sumTo_mul_right, ← hpt, sumTo_eqTab]
    field_alg
  rw [← hrc, ← sumTo_add]
  refine sumTo_congr _ (fun i hi => ?_)
  rw [hV i row hi hrow]
  field_alg

theorem take_snoc_eq {α : Type} (rs : List α) (b : α) (N : Nat) (h : rs.length = N) :
    (rs ++ [b]).take N = rs := by
  subst h; simp

theorem getD_snoc_eq {α : Type} (rs : List α) (b d : α) (N : Nat) (h : rs.length = N) :
    (rs ++ [b]).getD N d = b := by
  subst h; simp

theorem layerStep_snoc (m n : Nat) (rcT : Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) (c : LClaim F) (rs : List F) (β : F)
    (hrs : rs.length = m + n) :
    layerStep m n rcT wnext P E c (rs ++ [β]) =
      match scRun P (fun _ => 3) [] (sub c.v (shiftOf n c.w rcT)) rs with
      | none => none
      | some fin =>
        if fin = mul (mul (eqPoly c.pt (rs.take m)) (mle c.w (rs.drop m)))
            (add (add (E rs).1 (E rs).2.2) (mul (E rs).2.1 (E rs).2.2)) then
          some ⟨rs.take m, wnext (rs.drop m) β,
            add (E rs).1 (mul β (add (E rs).2.1 (mul β (E rs).2.2)))⟩
        else none := by
  unfold layerStep
  rw [take_snoc_eq rs β _ hrs, getD_snoc_eq rs β zero _ hrs]

/-- **Soundness of one layer.**  Let `V` be the layer's table and `S₀, S₁, S₂` the side tables
of the next layer `Vn`, with `V = S₀ + S₂ + S₁S₂ + rc` on the cube (`hrel`), and let the next
weights represent the batched sides (`hnext`: the claim the verifier hands on at `(rs, β)` is
true exactly when the batched side values are).  If the incoming claim is false, then for every
prover strategy the challenges `(rs, β) ∈ S^(m+n+1)` on which the layer accepts and its outgoing
claim is true are at most a `(3(m+n) + 2) / |S|` fraction. -/
theorem layer_sound (S : List F) (hS : S.Nodup) (m n : Nat) (rcT : Nat → F)
    (wnext : List F → F → Nat → F) (V S0 S1 S2 Vn : Nat → F)
    (hrel : ∀ i row, i < 2 ^ m → row < 2 ^ n →
      V (i + 2 ^ m * row) = add (add (add (S0 (i + 2 ^ m * row)) (S2 (i + 2 ^ m * row)))
        (mul (S1 (i + 2 ^ m * row)) (S2 (i + 2 ^ m * row)))) (rcT row))
    (hnext : ∀ (rs : List F) (β : F), rs.length = m + n →
      wsum m n (rs.take m) (wnext (rs.drop m) β) Vn
        = add (mle S0 rs) (mul β (add (mle S1 rs) (mul β (mle S2 rs)))))
    (P : List F → UniPoly F) (E : List F → F × F × F) (c : LClaim F) (hpt : c.pt.length = m)
    (hfalse : ¬ holds m n V c) :
    cntR S (layerLive m n rcT wnext P E c Vn) [] (m + n + 1) * S.length
      ≤ (3 * (m + n) + 2) * S.length ^ (m + n + 1) := by
  have hc0 : (sub c.v (shiftOf n c.w rcT)) ≠ cubeSum (layerTerms m c.pt c.w S0 S1 S2) (m + n) := by
    intro h
    apply hfalse
    show c.v = _
    rw [wsum_add_rc m n c.pt hpt c.w (fun x => add (add (S0 x) (S2 x)) (mul (S1 x) (S2 x))) rcT V hrel,
      ← layer_cubeSum, ← h]
    show c.v = add (sub c.v (shiftOf n c.w rcT)) _
    field_alg
  have hsc := sumcheck_terms_count S hS (m + n) 3 (layerTerms m c.pt c.w S0 S1 S2) (layerTerms_valid _ _ _ _ _ _)
    (layerTerms_deg _ _ _ _ _ _) P (sub c.v (shiftOf n c.w rcT)) hc0
  rw [cntR_append_len]
  have key := seq_count S (fun rs => decide (scRun P (fun _ => 3) [] (sub c.v (shiftOf n c.w rcT)) rs = some (evalMle (layerTerms m c.pt c.w S0 S1 S2) rs)))
    (fun p => cntR S (layerLive m n rcT wnext P E c Vn) p 1) [] (m + n) 1 ((m + n) * 3) 2 1 0
    (by simpa using hsc)
    (fun q _ => by
      have := cntR_le_const S (layerLive m n rcT wnext P E c Vn) 1 1 ([] ++ q) (fun q' _ => by
        unfold layerLive
        split
        · exact Nat.zero_le _
        · split <;> simp)
      simpa using this)
    (fun rs hrs hdead => by
      simp only [List.nil_append] at hdead ⊢
      have hle : cntR S (layerLive m n rcT wnext P E c Vn) rs 1 ≤ 2 := by
        cases hrun : scRun P (fun _ => 3) [] (sub c.v (shiftOf n c.w rcT)) rs with
        | none =>
          refine one_step_count S _ rs (fun _ => false) 2 (filter_false_len S 2) (fun β => ?_)
          unfold layerLive
          rw [layerStep_snoc m n rcT wnext P E c rs β hrs, hrun]
          exact Nat.zero_le _
        | some fin =>
          have hfin : fin ≠ evalMle (layerTerms m c.pt c.w S0 S1 S2) rs := by
            intro h; rw [h] at hrun; simp [hrun] at hdead
          let e := E rs
          have hm : m ≤ rs.length := by omega
          by_cases hchk : fin = mul (mul (eqPoly c.pt (rs.take m)) (mle c.w (rs.drop m)))
              (add (add e.1 e.2.2) (mul e.2.1 e.2.2))
          · have hne : ¬ (e.1 = mle S0 rs ∧ e.2.1 = mle S1 rs ∧ e.2.2 = mle S2 rs) := by
              rintro ⟨h0, h1, h2⟩
              apply hfin
              rw [hchk, layer_evalMle, eqF_mle m c.pt rs hpt hm, wF_mle m c.w rs hm, h0, h1, h2]
            refine one_step_count S _ rs _ 2 (horner2_agree_le S hS _ _ _ _ _ _ hne) (fun β => ?_)
            unfold layerLive
            rw [layerStep_snoc m n rcT wnext P E c rs β hrs, hrun]
            simp only []
            rw [ite_eq_left hchk]
            by_cases hb : holds m n Vn ⟨rs.take m, wnext (rs.drop m) β,
                add (E rs).1 (mul β (add (E rs).2.1 (mul β (E rs).2.2)))⟩
            · have hv : add (E rs).1 (mul β (add (E rs).2.1 (mul β (E rs).2.2)))
                  = add (mle S0 rs) (mul β (add (mle S1 rs) (mul β (mle S2 rs)))) := by
                have := hb; unfold holds at this; rw [hnext rs β hrs] at this; exact this
              show (if holds m n Vn _ then 1 else 0) ≤ _
              rw [ite_eq_left hb]
              exact Nat.le_of_eq (by simp [e, hv])
            · show (if holds m n Vn _ then 1 else 0) ≤ _
              rw [ite_eq_right hb]; exact Nat.zero_le _
          · refine one_step_count S _ rs (fun _ => false) 2 (filter_false_len S 2) (fun β => ?_)
            unfold layerLive
            rw [layerStep_snoc m n rcT wnext P E c rs β hrs, hrun]
            simp only []
            rw [ite_eq_right hchk]
            exact Nat.zero_le _
      have := Nat.mul_le_mul_right S.length hle
      simpa [Nat.mul_comm] using this)
  simpa [Nat.mul_comm 3, Nat.add_comm] using key

end Layer


/-! ## 6. The layers in sequence -/

theorem take_append_eq {α : Type} (l₁ l₂ : List α) (n : Nat) (h : l₁.length = n) :
    (l₁ ++ l₂).take n = l₁ := by subst h; simp

theorem drop_append_eq {α : Type} (l₁ l₂ : List α) (n : Nat) (h : l₁.length = n) :
    (l₁ ++ l₂).drop n = l₂ := by subst h; simp

section Gkr

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- `L` layers from layer index `k`, the first consuming `m + n + 1` challenges after `pre`. -/
def gkrRun (m n : Nat) (rcAt : Nat → Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) :
    Nat → Nat → List F → LClaim F → List F → Option (LClaim F)
  | _, 0, _, c, _ => some c
  | k, L + 1, pre, c, q =>
    match layerStep m n (rcAt k) wnext (fun p => P (pre ++ p)) (fun p => E (pre ++ p)) c
        (q.take (m + n + 1)) with
    | none => none
    | some c' => gkrRun m n rcAt wnext P E (k + 1) L (pre ++ q.take (m + n + 1)) c' (q.drop (m + n + 1))

theorem gkrRun_succ (m n : Nat) (rcAt : Nat → Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) (k L : Nat) (pre : List F) (c : LClaim F)
    (q₁ q₂ : List F) (h₁ : q₁.length = m + n + 1) :
    gkrRun m n rcAt wnext P E k (L + 1) pre c (q₁ ++ q₂) =
      match layerStep m n (rcAt k) wnext (fun p => P (pre ++ p)) (fun p => E (pre ++ p)) c q₁ with
      | none => none
      | some c' => gkrRun m n rcAt wnext P E (k + 1) L (pre ++ q₁) c' q₂ := by
  show (match layerStep m n (rcAt k) wnext (fun p => P (pre ++ p)) (fun p => E (pre ++ p)) c
      ((q₁ ++ q₂).take (m + n + 1)) with
    | none => none
    | some c' => gkrRun m n rcAt wnext P E (k + 1) L (pre ++ (q₁ ++ q₂).take (m + n + 1)) c'
        ((q₁ ++ q₂).drop (m + n + 1))) = _
  rw [take_append_eq q₁ q₂ _ h₁, drop_append_eq q₁ q₂ _ h₁]

theorem layerStep_pt (m n : Nat) (rcT : Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) (c c' : LClaim F) (q : List F)
    (hq : m + n ≤ q.length) (h : layerStep m n rcT wnext P E c q = some c') : c'.pt.length = m := by
  unfold layerStep at h
  split at h
  · cases h
  · split at h
    · cases h
      simp
      omega
    · cases h

/-- **Soundness of the layers in sequence.**  Starting from a false claim on layer `k`, for any
prover strategy, `L` layers followed by any continuation `g` (whose count is at most
`|S|^b M`, and at most `(e |S|^b M + |S|^b D) / |S|` from a false claim on layer `k + L`)
count at most `((L (3(m+n)+2) + e) |S|^(L(m+n+1)+b) M + |S|^(L(m+n+1)+b) D) / |S|`. -/
theorem gkr_sound (S : List F) (hS : S.Nodup) (m n : Nat) (rcAt : Nat → Nat → F)
    (wnext : List F → F → Nat → F) (Vt : Nat → Nat → F) (Sd : Nat → Nat → Nat → F) (K : Nat)
    (hrel : ∀ k i row, k < K → i < 2 ^ m → row < 2 ^ n →
      Vt k (i + 2 ^ m * row) = add (add (add (Sd k 0 (i + 2 ^ m * row)) (Sd k 2 (i + 2 ^ m * row)))
        (mul (Sd k 1 (i + 2 ^ m * row)) (Sd k 2 (i + 2 ^ m * row)))) (rcAt k row))
    (hnext : ∀ k (rs : List F) (β : F), k < K → rs.length = m + n →
      wsum m n (rs.take m) (wnext (rs.drop m) β) (Vt (k + 1))
        = add (mle (Sd k 0) rs) (mul β (add (mle (Sd k 1) rs) (mul β (mle (Sd k 2) rs)))))
    (P : List F → UniPoly F) (E : List F → F × F × F) (g : List F → LClaim F → Nat)
    (b e M D : Nat) (hg : ∀ p c', g p c' ≤ S.length ^ b * M)
    (hg' : ∀ p c', c'.pt.length = m → ¬ holds m n (Vt K) c' →
      g p c' * S.length ≤ e * S.length ^ b * M + S.length ^ b * D) :
    ∀ (L k : Nat) (pre : List F) (c : LClaim F), k + L = K → c.pt.length = m →
      ¬ holds m n (Vt k) c →
      cntR S (fun p => match gkrRun m n rcAt wnext P E k L pre c (p.drop pre.length) with
          | none => 0
          | some c' => g p c') pre (L * (m + n + 1)) * S.length
        ≤ (L * (3 * (m + n) + 2) + e) * S.length ^ (L * (m + n + 1) + b) * M
          + S.length ^ (L * (m + n + 1) + b) * D
  | 0, k, pre, c, hk, hpt, hfalse => by
    simp only [Nat.zero_mul, Nat.zero_add]
    show g pre c * S.length ≤ _
    rw [Nat.add_zero] at hk
    subst hk
    exact hg' pre c hpt hfalse
  | L + 1, k, pre, c, hk, hpt, hfalse => by
    have hlen : (L + 1) * (m + n + 1) = (m + n + 1) + L * (m + n + 1) := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, cntR_append_len]
    let live : List F → Bool := fun p =>
      match layerStep m n (rcAt k) wnext (fun p' => P (pre ++ p')) (fun p' => E (pre ++ p')) c
          (p.drop pre.length) with
      | none => false
      | some c' => decide (holds m n (Vt (k + 1)) c')
    have h₁ : cntR S (fun p => if live p then 1 else 0) pre (m + n + 1) * S.length
        ≤ (3 * (m + n) + 2) * S.length ^ (m + n + 1) := by
      rw [cntR_shift]
      have := layer_sound S hS m n (rcAt k) wnext (Vt k) (Sd k 0) (Sd k 1) (Sd k 2) (Vt (k + 1))
        (fun i row hi hrow => hrel k i row (by omega) hi hrow)
        (fun rs β hrs => hnext k rs β (by omega) hrs)
        (fun p' => P (pre ++ p')) (fun p' => E (pre ++ p')) c hpt hfalse
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      congr 1
      refine cntR_congr S _ _ _ [] (fun q _ => ?_)
      simp only [List.nil_append, live, drop_append_eq pre q _ rfl, layerLive]
      cases layerStep m n (rcAt k) wnext (fun p' => P (pre ++ p')) (fun p' => E (pre ++ p')) c q with
      | none => rfl
      | some c' => simp
    have key := seq_count S live (fun p => cntR S (fun p => match gkrRun m n rcAt wnext P E k (L + 1) pre c
          (p.drop pre.length) with
        | none => 0
        | some c' => g p c') p (L * (m + n + 1))) pre (m + n + 1) (L * (m + n + 1) + b)
      (3 * (m + n) + 2) (L * (3 * (m + n) + 2) + e) M D h₁
      (fun q _ => by
        have := cntR_le_const S (fun p => match gkrRun m n rcAt wnext P E k (L + 1) pre c
            (p.drop pre.length) with
          | none => 0
          | some c' => g p c') (S.length ^ b * M) (L * (m + n + 1)) (pre ++ q) (fun q' _ => by
            split
            · exact Nat.zero_le _
            · exact hg _ _)
        refine Nat.le_trans this (Nat.le_of_eq ?_)
        rw [Nat.pow_add]
        simp only [Nat.mul_comm, Nat.mul_assoc])
      (fun q hq hdead => by
        have hcongr : ∀ (c' : Option (LClaim F)),
            layerStep m n (rcAt k) wnext (fun p' => P (pre ++ p')) (fun p' => E (pre ++ p')) c q = c' →
            cntR S (fun p => match gkrRun m n rcAt wnext P E k (L + 1) pre c (p.drop pre.length) with
              | none => 0
              | some c' => g p c') (pre ++ q) (L * (m + n + 1))
            = cntR S (fun p => match c' with
              | none => 0
              | some c'' => match gkrRun m n rcAt wnext P E (k + 1) L (pre ++ q) c''
                  (p.drop (pre ++ q).length) with
                | none => 0
                | some c''' => g p c''') (pre ++ q) (L * (m + n + 1)) := by
          intro c' hc'
          refine cntR_congr S _ _ _ _ (fun q₂ _ => ?_)
          rw [List.append_assoc, drop_append_eq pre (q ++ q₂) _ rfl,
            gkrRun_succ m n rcAt wnext P E k L pre c q q₂ hq, hc', ← List.append_assoc,
            drop_append_eq (pre ++ q) q₂ _ rfl]
          cases c' <;> rfl
        cases hstep : layerStep m n (rcAt k) wnext (fun p' => P (pre ++ p')) (fun p' => E (pre ++ p'))
            c q with
        | none =>
          rw [hcongr none hstep]
          have := cntR_const S 0 (L * (m + n + 1)) (pre ++ q)
          simp only [Nat.zero_mul] at this
          rw [this, Nat.zero_mul]
          exact Nat.zero_le _
        | some c' =>
          rw [hcongr (some c') hstep]
          have hpt' := layerStep_pt m n (rcAt k) wnext _ _ c c' q (by omega) hstep
          have hf' : ¬ holds m n (Vt (k + 1)) c' := by
            intro h
            simp only [live, drop_append_eq pre q _ rfl, hstep] at hdead
            simp [h] at hdead
          exact gkr_sound S hS m n rcAt wnext Vt Sd K hrel hnext P E g b e M D hg hg' L (k + 1)
            (pre ++ q) c' (by omega) hpt' hf')
    have he : m + n + 1 + (L * (m + n + 1) + b) = (m + n + 1) + L * (m + n + 1) + b := by omega
    have hE : 3 * (m + n) + 2 + (L * (3 * (m + n) + 2) + e) = (L + 1) * (3 * (m + n) + 2) + e := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [he, hE] at key
    exact key

end Gkr


/-! ## 7. Keccak-f[1600] as the layers -/

section KeccakTables

variable {F : Type} [LawfulIntegralDomain F]

/-- The table of a batch of states `f i` (instance `i`, bit `row`), instance variables low,
rows `1600 … 2047` zero. -/
def stTab (m : Nat) (f : Nat → Nat → Bool) (x : Nat) : F :=
  if x / 2 ^ m < 1600 then bitVal (f (x % 2 ^ m) (x / 2 ^ m)) else zero

/-- The table of chi input `k` of the round applied to the states `f`. -/
def sideTab (m : Nat) (f : Nat → Nat → Bool) (k x : Nat) : F :=
  if x / 2 ^ m < 1600 then bitVal (sideBit (f (x % 2 ^ m)) k (x / 2 ^ m)) else zero

/-- The round constant as a row table. -/
def rcTab (rc : UInt64) (row : Nat) : F := if row < 1600 then bitVal (rcBit rc row) else zero

theorem stTab_at (m : Nat) (f : Nat → Nat → Bool) (i row : Nat) (hi : i < 2 ^ m) :
    (stTab m f (i + 2 ^ m * row) : F) = if row < 1600 then bitVal (f i row) else zero := by
  unfold stTab; rw [(mod_div_split m i row hi).1, (mod_div_split m i row hi).2]

theorem sideTab_at (m : Nat) (f : Nat → Nat → Bool) (k i row : Nat) (hi : i < 2 ^ m) :
    (sideTab m f k (i + 2 ^ m * row) : F) = if row < 1600 then bitVal (sideBit (f i) k row) else zero := by
  unfold sideTab; rw [(mod_div_split m i row hi).1, (mod_div_split m i row hi).2]

/-- **The layer relation** of one Keccak round on the tables: the next-to-output table is
`S₀ + S₂ + S₁S₂ + rc` of the input-side tables, at every point of the cube. -/
theorem keccak_layer_rel (h2 : add (one : F) one = zero) (m : Nat) (f : Nat → Nat → Bool)
    (rc : UInt64) (i row : Nat) (hi : i < 2 ^ m) :
    (stTab m (fun i => roundB (f i) rc) (i + 2 ^ m * row) : F) =
      add (add (add (sideTab m f 0 (i + 2 ^ m * row)) (sideTab m f 2 (i + 2 ^ m * row)))
        (mul (sideTab m f 1 (i + 2 ^ m * row)) (sideTab m f 2 (i + 2 ^ m * row)))) (rcTab rc row) := by
  rw [stTab_at m _ i row hi, sideTab_at m f 0 i row hi, sideTab_at m f 1 i row hi,
    sideTab_at m f 2 i row hi]
  unfold rcTab
  by_cases h : row < 1600
  · simp only [h, ite_true]
    exact roundB_embed h2 (f i) rc row
  · simp only [h, ite_false]
    field_alg

/-- The side map `k` on a row table: the eleven-term parity of `srcs`, at the chi input's lane. -/
def sideLin (k : Nat) (u : Nat → F) (row : Nat) : F :=
  if row < 1600 then
    DovetailBitLift.sumR ((srcs (sideIdx k (row / 64)) (row % 64)).map u) else zero

/-- Its transpose on row weights: `(Eₖᵀ w)(r') = Σ_row w(row) · #{s ∈ srcs(row) : s = r'}`. -/
def sideT (k : Nat) (w : Nat → F) (r' : Nat) : F :=
  sumTo (fun row => if row < 1600 then
      mul (w row) (DovetailBitLift.sumR ((srcs (sideIdx k (row / 64)) (row % 64)).map
        fun s => if s = r' then one else zero))
    else zero) (2 ^ 11)

/-- The next layer's weights after batching the three sides with `β` at the row point `rd`:
`Σ_k β^k Eₖᵀ eq(rd, ·)` in Horner form (the Rust `Row::Folded(rd, β)`). -/
def wnextK (rd : List F) (β : F) (r' : Nat) : F :=
  add (sideT 0 (eqTab rd) r') (mul β (add (sideT 1 (eqTab rd) r') (mul β (sideT 2 (eqTab rd) r'))))

theorem sumR_map_mul_right (c : F) : ∀ (l : List Nat) (g : Nat → F),
    mul (DovetailBitLift.sumR (l.map g)) c = DovetailBitLift.sumR (l.map fun s => mul (g s) c)
  | [], _ => zero_mul c
  | a :: l, g => by
    show mul (add (g a) (DovetailBitLift.sumR (l.map g))) c
      = add (mul (g a) c) (DovetailBitLift.sumR (l.map fun s => mul (g s) c))
    rw [right_distrib, sumR_map_mul_right c l g]

theorem sumTo_sumR (N : Nat) : ∀ (l : List Nat) (G : Nat → Nat → F),
    sumTo (fun r => DovetailBitLift.sumR (l.map fun s => G s r)) N
      = DovetailBitLift.sumR (l.map fun s => sumTo (G s) N)
  | [], _ => sumTo_zero_fun N
  | a :: l, G => by
    show sumTo (fun r => add (G a r) (DovetailBitLift.sumR (l.map fun s => G s r))) N
      = add (sumTo (G a) N) (DovetailBitLift.sumR (l.map fun s => sumTo (G s) N))
    rw [sumTo_add, sumTo_sumR N l G]

/-- **The transpose is the adjoint** of the side map over the 2048 rows. -/
theorem sideT_adjoint (k : Nat) (w u : Nat → F) :
    sumTo (fun r' => mul (sideT k w r') (u r')) (2 ^ 11)
      = sumTo (fun row => mul (w row) (sideLin k u row)) (2 ^ 11) := by
  unfold sideT
  simp only [← sumTo_mul_right]
  rw [sumTo_comm (fun r' row => mul (if row < 1600 then mul (w row) (DovetailBitLift.sumR
      ((srcs (sideIdx k (row / 64)) (row % 64)).map fun s => if s = r' then one else zero)) else zero)
      (u r'))]
  refine sumTo_congr _ (fun row _ => ?_)
  unfold sideLin
  by_cases h : row < 1600
  · simp only [h, ite_true]
    have e : ∀ r', mul (mul (w row) (DovetailBitLift.sumR
        ((srcs (sideIdx k (row / 64)) (row % 64)).map fun s => if s = r' then one else zero))) (u r')
        = mul (w row) (DovetailBitLift.sumR ((srcs (sideIdx k (row / 64)) (row % 64)).map
          fun s => if s = r' then u r' else zero)) := by
      intro r'
      rw [mul_assoc, sumR_map_mul_right]
      congr 2
      refine List.map_congr_left (fun s _ => ?_)
      split
      · exact one_mul _
      · exact zero_mul _
    rw [sumTo_congr _ (fun r' _ => e r'), sumTo_mul_left,
      sumTo_sumR (2 ^ 11) _ (fun s r' => if s = r' then u r' else zero)]
    congr 2
    refine List.map_congr_left (fun s hs => ?_)
    exact sumTo_ite_single u s (2 ^ 11) (by have := srcs_lt _ _ s hs; omega)
  · simp only [h, ite_false]
    rw [sumTo_eq_zero _ (fun _ _ => zero_mul _), mul_zero]

theorem sideTab_eq_sideLin (h2 : add (one : F) one = zero) (m : Nat) (f : Nat → Nat → Bool)
    (k i row : Nat) (hi : i < 2 ^ m) :
    (sideTab m f k (i + 2 ^ m * row) : F) = sideLin k (fun r => stTab m f (i + 2 ^ m * r)) row := by
  rw [sideTab_at m f k i row hi]
  unfold sideLin
  by_cases h : row < 1600
  · simp only [h, ite_true]
    unfold sideBit
    rw [bitVal_eB h2]
    congr 1
    refine List.map_congr_left (fun s hs => ?_)
    rw [stTab_at m f i s hi, ite_eq_left (srcs_lt _ _ s hs)]
  · simp only [h, ite_false]

theorem sumTo_horner (β : F) (f g h : Nat → F) (n : Nat) :
    sumTo (fun i => add (f i) (mul β (add (g i) (mul β (h i))))) n
      = add (sumTo f n) (mul β (add (sumTo g n) (mul β (sumTo h n)))) := by
  rw [sumTo_add, sumTo_mul_left]
  congr 2
  rw [← sumTo_mul_left, ← sumTo_add]

theorem wsum_horner (m n : Nat) (pt : List F) (β : F) (a b c V : Nat → F) :
    wsum m n pt (fun r => add (a r) (mul β (add (b r) (mul β (c r))))) V
      = add (wsum m n pt a V) (mul β (add (wsum m n pt b V) (mul β (wsum m n pt c V)))) := by
  unfold wsum
  rw [← sumTo_horner]
  refine sumTo_congr _ (fun row _ => ?_)
  rw [← sumTo_horner]
  refine sumTo_congr _ (fun i _ => ?_)
  dsimp only
  field_alg

theorem wsum_sideT (h2 : add (one : F) one = zero) (m : Nat) (f : Nat → Nat → Bool) (k : Nat)
    (ρ rd : List F) (hρ : ρ.length = m) (hrd : rd.length = 11) :
    wsum m 11 ρ (sideT k (eqTab rd)) (stTab m f) = mle (sideTab m f k) (ρ ++ rd) := by
  rw [mle_append_sum, hρ, hrd]
  unfold wsum
  have r1 : sumTo (fun k' => mul (eqTab rd k') (sumTo (fun j => mul (eqTab ρ j)
        (sideTab m f k (j + 2 ^ m * k'))) (2 ^ m))) (2 ^ 11)
      = sumTo (fun j => mul (eqTab ρ j) (sumTo (fun k' => mul (eqTab rd k')
        (sideTab m f k (j + 2 ^ m * k'))) (2 ^ 11))) (2 ^ m) := by
    rw [sumTo_congr _ (fun k' _ => (sumTo_mul_left _ _ _).symm),
      sumTo_comm (fun k' j => mul (eqTab rd k') (mul (eqTab ρ j) (sideTab m f k (j + 2 ^ m * k'))))]
    refine sumTo_congr _ (fun j _ => ?_)
    rw [← sumTo_mul_left]
    exact sumTo_congr _ (fun _ _ => by field_alg)
  have r2 : sumTo (fun row => sumTo (fun i => mul (mul (eqTab ρ i) (sideT k (eqTab rd) row))
        (stTab m f (i + 2 ^ m * row))) (2 ^ m)) (2 ^ 11)
      = sumTo (fun i => mul (eqTab ρ i) (sumTo (fun row => mul (sideT k (eqTab rd) row)
        (stTab m f (i + 2 ^ m * row))) (2 ^ 11))) (2 ^ m) := by
    rw [sumTo_comm (fun row i => mul (mul (eqTab ρ i) (sideT k (eqTab rd) row))
      (stTab m f (i + 2 ^ m * row)))]
    refine sumTo_congr _ (fun i _ => ?_)
    rw [← sumTo_mul_left]
    exact sumTo_congr _ (fun _ _ => mul_assoc _ _ _)
  rw [r1, r2]
  refine sumTo_congr _ (fun i hi => ?_)
  rw [sideT_adjoint]
  exact congrArg (mul (eqTab ρ i)) (sumTo_congr _ (fun row _ =>
    congrArg (mul (eqTab rd row)) (sideTab_eq_sideLin h2 m f k i row hi).symm))

/-- **The batched transpose represents the batched sides** (`hnext` of `gkr_sound` for Keccak). -/
theorem keccak_next (h2 : add (one : F) one = zero) (m : Nat) (f : Nat → Nat → Bool)
    (rs : List F) (β : F) (hrs : rs.length = m + 11) :
    wsum m 11 (rs.take m) (wnextK (rs.drop m) β) (stTab m f)
      = add (mle (sideTab m f 0) rs) (mul β (add (mle (sideTab m f 1) rs) (mul β (mle (sideTab m f 2) rs)))) := by
  have hρ : (rs.take m).length = m := by simp; omega
  have hrd : (rs.drop m).length = 11 := by simp; omega
  unfold wnextK
  rw [wsum_horner, wsum_sideT h2 m f 0 _ _ hρ hrd, wsum_sideT h2 m f 1 _ _ hρ hrd,
    wsum_sideT h2 m f 2 _ _ hρ hrd, List.take_append_drop]

end KeccakTables

/-- The state at GKR layer `k` (layer `0` the output) of the rounds `rcs` in GKR order applied
to `inp`: the rounds `rcs[L-1], …, rcs[k]`, in that order. -/
def gkrState (rcs : List UInt64) (inp : Nat → Bool) (k : Nat) : Nat → Bool :=
  (rcs.drop k).foldr (fun rc g => roundB g rc) inp

theorem gkrState_succ (rcs : List UInt64) (inp : Nat → Bool) (k : Nat) (hk : k < rcs.length) :
    gkrState rcs inp k = roundB (gkrState rcs inp (k + 1)) (rcs.getD k 0) := by
  unfold gkrState
  rw [List.drop_eq_getElem_cons hk, List.foldr_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  rfl

theorem gkrState_len (rcs : List UInt64) (inp : Nat → Bool) : gkrState rcs inp rcs.length = inp := by
  unfold gkrState; simp

/-- Keccak's round constants in GKR order: round 24's constant first. -/
def keccakRCgkr : List UInt64 := keccakRC.toList.reverse

theorem keccakRCgkr_length : keccakRCgkr.length = 24 := by decide

theorem foldl_keccakRound_ofBits : ∀ (l : List UInt64) (f : Nat → Bool),
    l.foldl keccakRound (ofBits f) = ofBits (l.foldl (fun g rc => roundB g rc) f)
  | [], _ => rfl
  | rc :: l, f => by
    rw [List.foldl_cons, List.foldl_cons, keccakRound_ofBits, foldl_keccakRound_ofBits l]

/-- **The layers compute Keccak-f[1600]**: layer `0` of the GKR trace from `inp` is `keccakF`. -/
theorem gkrState_zero_keccakF (inp : Nat → Bool) :
    ofBits (gkrState keccakRCgkr inp 0) = keccakF (ofBits inp) := by
  unfold gkrState keccakRCgkr keccakF
  rw [List.drop_zero, List.foldr_reverse, ← Array.foldl_toList, foldl_keccakRound_ofBits]


/-! ## 8. The committed table, public bits, and the claim reduction -/

/-- Bit `row` of instance `i`'s state as the statement fixes it: a cell `y` of record `i` of the
committed table `H` (index `y + 2^Y i`) when `slot row = some y`, the public bit `pub i row`
when `slot row = none`. -/
def stateOf (Y : Nat) (slot : Nat → Option Nat) (pub : Nat → Nat → Bool) (H : Nat → Bool)
    (i row : Nat) : Bool :=
  match slot row with
  | some y => H (y + 2 ^ Y * i)
  | none => pub i row

section Reduce

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- `G(y) = Σ_{row < 1600, slot row = y} w(row)`: the row weights carried to the cells. -/
def gWeights (slot : Nat → Option Nat) (w : Nat → F) (y : Nat) : F :=
  sumTo (fun row => if row < 1600 ∧ slot row = some y then w row else zero) (2 ^ 11)

/-- The public rows' share `Σ_{row public} w(row) Σ_i eq(ρ, i) pub(i, row)`, which the verifier
computes and moves to the right-hand side. -/
def pubShift (m : Nat) (slot : Nat → Option Nat) (pub : Nat → Nat → Bool) (ρ : List F)
    (w : Nat → F) : F :=
  sumTo (fun row => if row < 1600 ∧ slot row = none then
    mul (w row) (sumTo (fun i => mul (eqTab ρ i) (bitVal (pub i row))) (2 ^ m)) else zero) (2 ^ 11)

/-- `A(t) = Σ_y G(y) H(y, t)`, `H(y, t) = hT (y + 2^Y t)`. -/
def aTab (Y : Nat) (G hT : Nat → F) (t : Nat) : F :=
  sumTo (fun y => mul (G y) (hT (y + 2 ^ Y * t))) (2 ^ Y)

/-- The claim on the committed table: `Σ_t eq(ρ, t) Σ_y G(y) H(y, t)`. -/
def hSum (m Y : Nat) (ρ : List F) (G hT : Nat → F) : F :=
  sumTo (fun t => mul (eqTab ρ t) (aTab Y G hT t)) (2 ^ m)

omit [DecidableEq F] in
theorem aTab_rows (Y : Nat) (slot : Nat → Option Nat) (w : Nat → F) (H : Nat → Bool)
    (hslot : ∀ row y, row < 1600 → slot row = some y → y < 2 ^ Y) (t : Nat) :
    aTab Y (gWeights slot w) (fun x => bitVal (H x)) t
      = sumTo (fun row => if row < 1600 then
          (match slot row with
           | some y => mul (w row) (bitVal (H (y + 2 ^ Y * t)))
           | none => zero) else zero) (2 ^ 11) := by
  unfold aTab gWeights
  rw [sumTo_congr _ (fun y _ => (sumTo_mul_right _ _ _).symm),
    sumTo_comm (fun y row => mul (if row < 1600 ∧ slot row = some y then w row else zero)
      (bitVal (H (y + 2 ^ Y * t))))]
  refine sumTo_congr _ (fun row _ => ?_)
  by_cases h : row < 1600
  · rw [ite_eq_left h]
    cases hs : slot row with
    | none =>
      exact sumTo_eq_zero _ (fun y _ => by simp [zero_mul])
    | some y₀ =>
      show _ = mul (w row) (bitVal (H (y₀ + 2 ^ Y * t)))
      rw [← sumTo_ite_single (fun y => mul (w row) (bitVal (H (y + 2 ^ Y * t)))) y₀ (2 ^ Y)
        (hslot row y₀ h hs)]
      refine sumTo_congr _ (fun y _ => ?_)
      by_cases hy : y₀ = y
      · subst hy; simp [h]
      · have : ¬ (row < 1600 ∧ some y₀ = some y) := fun ⟨_, e⟩ => hy (Option.some.inj e)
        simp only [this, ite_false, hy, zero_mul]
  · rw [ite_eq_right h]
    exact sumTo_eq_zero _ (fun y _ => by simp [h, zero_mul])

omit [DecidableEq F] in
/-- **Public bits move to the right-hand side.**  A layer claim on the states the statement
fixes is the claim on the committed table plus the public share. -/
theorem wsum_stateOf (m Y : Nat) (slot : Nat → Option Nat) (pub : Nat → Nat → Bool)
    (H : Nat → Bool) (hslot : ∀ row y, row < 1600 → slot row = some y → y < 2 ^ Y)
    (ρ : List F) (w : Nat → F) :
    wsum m 11 ρ w (stTab m (stateOf Y slot pub H))
      = add (hSum m Y ρ (gWeights slot w) (fun x => bitVal (H x))) (pubShift m slot pub ρ w) := by
  unfold hSum
  rw [sumTo_congr _ (fun t _ => by rw [aTab_rows Y slot w H hslot t])]
  rw [sumTo_congr _ (fun t _ => (sumTo_mul_left _ _ _).symm)]
  rw [sumTo_comm (fun t row => mul (eqTab ρ t) (if row < 1600 then
          (match slot row with
           | some y => mul (w row) (bitVal (H (y + 2 ^ Y * t)))
           | none => zero) else zero))]
  unfold wsum pubShift
  rw [← sumTo_add]
  refine sumTo_congr _ (fun row _ => ?_)
  rw [← sumTo_mul_left]
  by_cases h : row < 1600
  · cases hs : slot row with
    | none =>
      have hz : sumTo (fun i => mul (eqTab ρ i) (if row < 1600 then
          (match (none : Option Nat) with
           | some y => mul (w row) (bitVal (H (y + 2 ^ Y * i)))
           | none => zero) else zero)) (2 ^ m) = zero :=
        sumTo_eq_zero _ (fun i _ => by simp [mul_zero])
      rw [ite_eq_left (⟨h, rfl⟩ : row < 1600 ∧ (none : Option Nat) = none), hz, zero_add]
      refine sumTo_congr _ (fun i hi => ?_)
      rw [stTab_at m _ i row hi, ite_eq_left h]
      simp only [stateOf, hs]
      field_alg
    | some y =>
      rw [ite_eq_right (fun hh : row < 1600 ∧ (some y : Option Nat) = none => by cases hh.2), add_zero]
      refine sumTo_congr _ (fun i hi => ?_)
      rw [stTab_at m _ i row hi, ite_eq_left h]
      simp only [stateOf, hs, h, ite_true]
      field_alg
  · have hn : ¬ (row < 1600 ∧ slot row = none) := fun ⟨e, _⟩ => h e
    rw [ite_eq_right hn, add_zero]
    refine sumTo_congr _ (fun i hi => ?_)
    rw [stTab_at m _ i row hi, ite_eq_right h, ite_eq_right h]
    field_alg

/-- `H(y, τ)`: the committed table with its record variables bound to `τ`. -/
def hTau (Y : Nat) (hT : Nat → F) (τ : List F) (y : Nat) : F := mle (fun t => hT (y + 2 ^ Y * t)) τ

omit [DecidableEq F] in
theorem mle_aTab (Y : Nat) (G hT : Nat → F) (τ : List F) :
    mle (aTab Y G hT) τ = sumTo (fun y => mul (G y) (hTau Y hT τ y)) (2 ^ Y) := by
  unfold aTab hTau
  rw [mle_sumTo (fun y t => mul (G y) (hT (y + 2 ^ Y * t)))]
  exact sumTo_congr _ (fun y _ => mle_scale _ _ _)

omit [DecidableEq F] in
theorem mle_hTau (Y : Nat) (hT : Nat → F) (τ ys : List F) (hys : ys.length = Y) :
    mle (hTau Y hT τ) ys = mle hT (ys ++ τ) := by
  rw [mle_append_sum, mle_eq_sum, hys]
  unfold hTau
  rw [sumTo_congr _ (fun j _ => by rw [mle_eq_sum])]
  rw [sumTo_congr _ (fun j _ => (sumTo_mul_left _ _ _).symm),
    sumTo_comm (fun j k => mul (eqTab ys j) (mul (eqTab τ k) (hT (j + 2 ^ Y * k))))]
  refine sumTo_congr _ (fun k _ => ?_)
  rw [← sumTo_mul_left]
  exact sumTo_congr _ (fun _ _ => by field_alg)

/-- Phase 1's summand: `eq(ρ₁, t) A₁(t) + λ eq(ρ₂, t) A₂(t)` over the record variables. -/
def crTerms1 (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (lam : F) : List (Term F) :=
  [(one, [Factor.full (eqTab ρ₁), Factor.full A₁]), (lam, [Factor.full (eqTab ρ₂), Factor.full A₂])]

/-- Phase 2's summand: `(G₁ + γ G₂)(y) H(y, τ)` over the cell variables. -/
def crTerms2 (G₁ G₂ Hτ : Nat → F) (γ : F) : List (Term F) :=
  [(one, [Factor.full G₁, Factor.full Hτ]), (γ, [Factor.full G₂, Factor.full Hτ])]

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem full_terms_valid (ts : List (Term F)) (h : ∀ t, t ∈ ts → ∀ f, f ∈ t.2 → ∃ tab, f = Factor.full tab) :
    TermsValid ts := by
  intro t ht f hf
  obtain ⟨tab, rfl⟩ := h t ht f hf
  exact Factor.full_valid tab

omit [DecidableEq F] in
theorem crTerms1_valid (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (lam : F) :
    TermsValid (crTerms1 ρ₁ ρ₂ A₁ A₂ lam) := by
  refine full_terms_valid _ (fun t ht f hf => ?_)
  simp only [crTerms1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨_, rfl⟩

omit [DecidableEq F] in
theorem crTerms2_valid (G₁ G₂ Hτ : Nat → F) (γ : F) : TermsValid (crTerms2 G₁ G₂ Hτ γ) := by
  refine full_terms_valid _ (fun t ht f hf => ?_)
  simp only [crTerms2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨_, rfl⟩

omit [DecidableEq F] in
theorem crTerms1_deg (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (lam : F) :
    ∀ t, t ∈ crTerms1 ρ₁ ρ₂ A₁ A₂ lam → ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [crTerms1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]

omit [DecidableEq F] in
theorem crTerms2_deg (G₁ G₂ Hτ : Nat → F) (γ : F) :
    ∀ t, t ∈ crTerms2 G₁ G₂ Hτ γ → ∀ i, termDeg t i ≤ 2 := by
  intro t ht i
  simp only [crTerms2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp [termDeg, Factor.full]

omit [DecidableEq F] in
theorem crTerms1_cubeSum (m : Nat) (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (lam : F) :
    cubeSum (crTerms1 ρ₁ ρ₂ A₁ A₂ lam) m
      = add (sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m))
          (mul lam (sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m))) := by
  unfold cubeSum
  rw [← sumTo_mul_left, ← sumTo_add]
  refine sumTo_congr _ (fun t _ => ?_)
  simp only [crTerms1, evalTerms, prodAt, Factor.full]
  field_alg

omit [DecidableEq F] in
theorem crTerms1_evalMle (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (lam : F) (τ : List F) :
    evalMle (crTerms1 ρ₁ ρ₂ A₁ A₂ lam) τ
      = add (mul (mle (eqTab ρ₁) τ) (mle A₁ τ)) (mul lam (mul (mle (eqTab ρ₂) τ) (mle A₂ τ))) := by
  simp only [crTerms1, evalMle, prodMle, Factor.full]
  field_alg

omit [DecidableEq F] in
theorem crTerms2_cubeSum (Y : Nat) (G₁ G₂ Hτ : Nat → F) (γ : F) :
    cubeSum (crTerms2 G₁ G₂ Hτ γ) Y
      = add (sumTo (fun y => mul (G₁ y) (Hτ y)) (2 ^ Y)) (mul γ (sumTo (fun y => mul (G₂ y) (Hτ y)) (2 ^ Y))) := by
  unfold cubeSum
  rw [← sumTo_mul_left, ← sumTo_add]
  refine sumTo_congr _ (fun t _ => ?_)
  simp only [crTerms2, evalTerms, prodAt, Factor.full]
  field_alg

omit [DecidableEq F] in
theorem crTerms2_evalMle (G₁ G₂ Hτ : Nat → F) (γ : F) (ys : List F) :
    evalMle (crTerms2 G₁ G₂ Hτ γ) ys
      = mul (add (mle G₁ ys) (mul γ (mle G₂ ys))) (mle Hτ ys) := by
  simp only [crTerms2, evalMle, prodMle, Factor.full]
  field_alg

/-! ### The verifier of the claim reduction -/

/-- Phase 2 from `pre`: the sum-check over the `Y` cell variables of `(G₁ + γG₂)(y) H(y, τ)` with
claim `a₁ + γ a₂`, the prover's value `v_h = VH (pre ++ ys)` and the final check
`(G̃₁ + γ G̃₂)(ys) · v_h`; the output is the claim `H̃(ys ++ τ) = v_h`. -/
def crP2 (Y : Nat) (G₁ G₂ : Nat → F) (P : List F → UniPoly F) (VH : List F → F) (τ : List F)
    (a : F × F) (γ : F) (pre q : List F) : Option (List F × F) :=
  match scRun (fun p => P (pre ++ p)) (fun _ => 2) [] (add a.1 (mul γ a.2)) (q.take Y) with
  | none => none
  | some f₂ =>
    if f₂ = mul (add (mle G₁ (q.take Y)) (mul γ (mle G₂ (q.take Y)))) (VH (pre ++ q.take Y)) then
      some (q.take Y ++ τ, VH (pre ++ q.take Y))
    else none

/-- Draw `γ`, then phase 2. -/
def crG (Y : Nat) (G₁ G₂ : Nat → F) (P : List F → UniPoly F) (VH : List F → F) (τ : List F)
    (a : F × F) (pre : List F) : List F → Option (List F × F)
  | [] => none
  | γ :: q => crP2 Y G₁ G₂ P VH τ a γ (pre ++ [γ]) q

/-- Phase 1 after `λ`: the sum-check over the `m` record variables of
`eq(ρ₁, t) A₁(t) + λ eq(ρ₂, t) A₂(t)` with claim `θ₁ + λ θ₂`, the prover's `(a₁, a₂) = AV (pre ++ τ)`
and the final check `eq(ρ₁, τ) a₁ + λ eq(ρ₂, τ) a₂`. -/
def crP1 (m Y : Nat) (ρ₁ ρ₂ : List F) (G₁ G₂ : Nat → F) (θ₁ θ₂ : F) (P : List F → UniPoly F)
    (AV : List F → F × F) (VH : List F → F) (lam : F) (pre q : List F) : Option (List F × F) :=
  match scRun (fun p => P (pre ++ p)) (fun _ => 2) [] (add θ₁ (mul lam θ₂)) (q.take m) with
  | none => none
  | some f₁ =>
    if f₁ = add (mul (eqPoly ρ₁ (q.take m)) (AV (pre ++ q.take m)).1)
        (mul lam (mul (eqPoly ρ₂ (q.take m)) (AV (pre ++ q.take m)).2)) then
      crG Y G₁ G₂ P VH (q.take m) (AV (pre ++ q.take m)) (pre ++ q.take m) (q.drop m)
    else none

/-- **The claim reduction's verifier** on challenges `λ :: τ ++ γ :: ys` after `pre`: two claims
`Σ_t eq(ρⱼ, t) Σ_y Gⱼ(y) H(y, t) = θⱼ` become one claim `H̃(ys ++ τ) = v_h`. -/
def crRun (m Y : Nat) (ρ₁ ρ₂ : List F) (G₁ G₂ : Nat → F) (θ₁ θ₂ : F) (P : List F → UniPoly F)
    (AV : List F → F × F) (VH : List F → F) (pre : List F) : List F → Option (List F × F)
  | [] => none
  | lam :: q => crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH lam (pre ++ [lam]) q

/-- What a stage's outcome contributes to a count: nothing on rejection, the continuation's count
`g` on an output claim. -/
def outCnt (g : List F → List F × F → Nat) (o : Option (List F × F)) (p : List F) : Nat :=
  match o with
  | none => 0
  | some r => g p r

omit [LawfulIntegralDomain F] [DecidableEq F] in
theorem outCnt_le (g : List F → List F × F → Nat) (B : Nat) (hg : ∀ p r, g p r ≤ B)
    (o : Option (List F × F)) (p : List F) : outCnt g o p ≤ B := by
  cases o with
  | none => exact Nat.zero_le _
  | some r => exact hg p r

theorem crP2_some (Y : Nat) (G₁ G₂ : Nat → F) (P : List F → UniPoly F) (VH : List F → F)
    (τ : List F) (a : F × F) (γ : F) (pre q : List F) (r : List F × F)
    (h : crP2 Y G₁ G₂ P VH τ a γ pre q = some r) :
    scRun (fun p => P (pre ++ p)) (fun _ => 2) [] (add a.1 (mul γ a.2)) (q.take Y)
        = some (mul (add (mle G₁ (q.take Y)) (mul γ (mle G₂ (q.take Y)))) (VH (pre ++ q.take Y)))
      ∧ r = (q.take Y ++ τ, VH (pre ++ q.take Y)) := by
  unfold crP2 at h
  split at h
  · cases h
  · rename_i f₂ hrun
    split at h
    · rename_i hc
      cases h
      exact ⟨by rw [hrun, hc], rfl⟩
    · cases h

theorem crP1_eq (m Y : Nat) (ρ₁ ρ₂ : List F) (G₁ G₂ : Nat → F) (θ₁ θ₂ : F) (P : List F → UniPoly F)
    (AV : List F → F × F) (VH : List F → F) (lam : F) (pre τ q : List F) (hτ : τ.length = m) :
    crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH lam pre (τ ++ q) =
      match scRun (fun p => P (pre ++ p)) (fun _ => 2) [] (add θ₁ (mul lam θ₂)) τ with
      | none => none
      | some f₁ =>
        if f₁ = add (mul (eqPoly ρ₁ τ) (AV (pre ++ τ)).1) (mul lam (mul (eqPoly ρ₂ τ) (AV (pre ++ τ)).2))
        then crG Y G₁ G₂ P VH τ (AV (pre ++ τ)) (pre ++ τ) q
        else none := by
  unfold crP1
  rw [take_append_eq τ q _ hτ, drop_append_eq τ q _ hτ]

/-! ### Soundness of the claim reduction, stage by stage -/

variable (S : List F) (hS : S.Nodup) (Y : Nat) (hT : Nat → F) (P : List F → UniPoly F)
  (VH : List F → F) (g : List F → List F × F → Nat) (b e M D : Nat)
  (hg : ∀ p r, g p r ≤ S.length ^ b * M)
  (hg' : ∀ p r, r.2 ≠ mle hT r.1 → g p r * S.length ≤ e * S.length ^ b * M + S.length ^ b * D)

include hS hg hg' in
theorem crP2_sound (G₁ G₂ : Nat → F) (τ : List F) (a : F × F) (γ : F) (pre : List F)
    (hfalse : add a.1 (mul γ a.2) ≠ cubeSum (crTerms2 G₁ G₂ (hTau Y hT τ) γ) Y) :
    cntR S (fun p => outCnt g (crP2 Y G₁ G₂ P VH τ a γ pre (p.drop pre.length)) p) pre Y * S.length
      ≤ (Y * 2 + e) * S.length ^ (Y + b) * M + S.length ^ (Y + b) * D := by
  let live : List F → Bool := fun p => match crP2 Y G₁ G₂ P VH τ a γ pre (p.drop pre.length) with
    | none => false
    | some r => decide (r.2 = mle hT r.1)
  have h₁ : cntR S (fun p => if live p then 1 else 0) pre Y * S.length ≤ Y * 2 * S.length ^ Y := by
    have hsc := sumcheck_terms_count S hS Y 2 (crTerms2 G₁ G₂ (hTau Y hT τ) γ) (crTerms2_valid _ _ _ _)
      (crTerms2_deg _ _ _ _) (fun p => P (pre ++ p)) _ hfalse
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) hsc
    rw [cntR_shift]
    refine cntR_mono S _ _ Y [] (fun q hq => ?_)
    simp only [List.nil_append]
    by_cases hl : live (pre ++ q) = true
    · rw [ite_eq_left hl]
      simp only [live, drop_append_eq pre q _ rfl] at hl
      cases hc : crP2 Y G₁ G₂ P VH τ a γ pre q with
      | none => rw [hc] at hl; cases hl
      | some r =>
        rw [hc] at hl
        have hv : r.2 = mle hT r.1 := of_decide_eq_true hl
        obtain ⟨hrun, hr⟩ := crP2_some Y G₁ G₂ P VH τ a γ pre q r hc
        rw [List.take_of_length_le (by omega)] at hrun hr
        subst hr
        have : scRun (fun p => P (pre ++ p)) (fun _ => 2) [] (add a.1 (mul γ a.2)) q
            = some (evalMle (crTerms2 G₁ G₂ (hTau Y hT τ) γ) q) := by
          rw [hrun, crTerms2_evalMle, mle_hTau Y hT τ q hq, ← hv]
        simp [this]
    · rw [ite_eq_right hl]; exact Nat.zero_le _
  exact seq_count S live _ pre Y b (Y * 2) e M D h₁
    (fun q _ => outCnt_le g _ hg _ _)
    (fun q _ hdead => by
      simp only [live, drop_append_eq pre q _ rfl] at hdead ⊢
      cases hc : crP2 Y G₁ G₂ P VH τ a γ pre q with
      | none => simp [outCnt]
      | some r =>
        rw [hc] at hdead
        exact hg' _ r (of_decide_eq_false hdead))

include hS hg hg' in
theorem crG_sound (G₁ G₂ : Nat → F) (τ : List F) (a : F × F) (pre : List F)
    (hne : ¬ (a.1 = mle (aTab Y G₁ hT) τ ∧ a.2 = mle (aTab Y G₂ hT) τ)) :
    cntR S (fun p => outCnt g (crG Y G₁ G₂ P VH τ a pre (p.drop pre.length)) p) pre (1 + Y) * S.length
      ≤ (1 + (Y * 2 + e)) * S.length ^ (1 + (Y + b)) * M + S.length ^ (1 + (Y + b)) * D := by
  rw [cntR_append_len]
  let live : List F → Bool := fun p =>
    decide (add a.1 (mul (p.getD pre.length zero) a.2)
      = add (mle (aTab Y G₁ hT) τ) (mul (p.getD pre.length zero) (mle (aTab Y G₂ hT) τ)))
  refine seq_count S live _ pre 1 (Y + b) 1 (Y * 2 + e) M D ?_ ?_ ?_
  · have := one_step_count S (fun p => if live p then 1 else 0) pre
      (fun γ => decide (add a.1 (mul γ a.2) = add (mle (aTab Y G₁ hT) τ) (mul γ (mle (aTab Y G₂ hT) τ)))) 1
      (lin_agree_le S hS _ _ _ _ hne)
      (fun γ => by simp [live])
    simpa using Nat.mul_le_mul_right S.length this
  · intro q _
    refine Nat.le_trans (cntR_le_const S _ (S.length ^ b * M) Y _ (fun _ _ => outCnt_le g _ hg _ _))
      (Nat.le_of_eq ?_)
    rw [Nat.pow_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  · intro q hq hdead
    obtain ⟨γ, rfl⟩ : ∃ γ, q = [γ] := by
      match q, hq with
      | [γ], _ => exact ⟨γ, rfl⟩
    have hcon : cntR S (fun p => outCnt g (crG Y G₁ G₂ P VH τ a pre (p.drop pre.length)) p)
        (pre ++ [γ]) Y = cntR S (fun p => outCnt g (crP2 Y G₁ G₂ P VH τ a γ (pre ++ [γ])
          (p.drop (pre ++ [γ]).length)) p) (pre ++ [γ]) Y := by
      refine cntR_congr S _ _ Y _ (fun q₃ _ => ?_)
      rw [List.append_assoc, drop_append_eq pre ([γ] ++ q₃) _ rfl, ← List.append_assoc,
        drop_append_eq (pre ++ [γ]) q₃ _ rfl]
      rfl
    rw [hcon]
    refine crP2_sound S hS Y hT P VH g b e M D hg hg' G₁ G₂ τ a γ (pre ++ [γ]) ?_
    rw [crTerms2_cubeSum, ← mle_aTab, ← mle_aTab]
    intro h
    simp only [live, getD_snoc_eq pre γ zero _ rfl] at hdead
    exact absurd h (of_decide_eq_false hdead)

include hS hg hg' in
theorem crP1_sound (m : Nat) (ρ₁ ρ₂ : List F) (hρ₁ : ρ₁.length = m) (hρ₂ : ρ₂.length = m)
    (G₁ G₂ : Nat → F) (θ₁ θ₂ : F) (AV : List F → F × F) (lam : F) (pre : List F)
    (hfalse : add θ₁ (mul lam θ₂) ≠ cubeSum (crTerms1 ρ₁ ρ₂ (aTab Y G₁ hT) (aTab Y G₂ hT) lam) m) :
    cntR S (fun p => outCnt g (crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH lam pre (p.drop pre.length)) p)
        pre (m + (1 + Y)) * S.length
      ≤ (m * 2 + (1 + (Y * 2 + e))) * S.length ^ (m + (1 + (Y + b))) * M
        + S.length ^ (m + (1 + (Y + b))) * D := by
  rw [cntR_append_len]
  let ts := crTerms1 ρ₁ ρ₂ (aTab Y G₁ hT) (aTab Y G₂ hT) lam
  let live : List F → Bool := fun p =>
    decide (scRun (fun p' => P (pre ++ p')) (fun _ => 2) [] (add θ₁ (mul lam θ₂)) (p.drop pre.length)
      = some (evalMle ts (p.drop pre.length)))
  refine seq_count S live _ pre m (1 + (Y + b)) (m * 2) (1 + (Y * 2 + e)) M D ?_ ?_ ?_
  · have hsc := sumcheck_terms_count S hS m 2 ts (crTerms1_valid _ _ _ _ _) (crTerms1_deg _ _ _ _ _)
      (fun p => P (pre ++ p)) _ hfalse
    refine Nat.le_trans (Nat.le_of_eq ?_) hsc
    rw [cntR_shift]
    congr 1
    exact cntR_congr S _ _ m [] (fun q _ => by simp [live, drop_append_eq pre q _ rfl])
  · intro q _
    refine Nat.le_trans (cntR_le_const S _ (S.length ^ b * M) (1 + Y) _
      (fun _ _ => outCnt_le g _ hg _ _)) (Nat.le_of_eq ?_)
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  · intro q hq hdead
    have hcon : ∀ o : Option Unit,
        (∀ q₂ : List F, crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH lam pre (q ++ q₂)
          = (match o with | none => none | some _ => crG Y G₁ G₂ P VH q (AV (pre ++ q)) (pre ++ q) q₂)) →
        cntR S (fun p => outCnt g (crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH lam pre (p.drop pre.length)) p)
          (pre ++ q) (1 + Y)
        = cntR S (fun p => match o with
            | none => 0
            | some _ => outCnt g (crG Y G₁ G₂ P VH q (AV (pre ++ q)) (pre ++ q)
                (p.drop (pre ++ q).length)) p) (pre ++ q) (1 + Y) := by
      intro o ho
      refine cntR_congr S _ _ _ _ (fun q₂ _ => ?_)
      rw [List.append_assoc, drop_append_eq pre (q ++ q₂) _ rfl, ho q₂, ← List.append_assoc,
        drop_append_eq (pre ++ q) q₂ _ rfl]
      cases o <;> rfl
    have hzero : cntR S (fun p => (match (none : Option Unit) with
        | none => 0
        | some _ => outCnt g (crG Y G₁ G₂ P VH q (AV (pre ++ q)) (pre ++ q)
            (p.drop (pre ++ q).length)) p)) (pre ++ q) (1 + Y) = 0 := by
      have := cntR_const S 0 (1 + Y) (pre ++ q)
      simpa using this
    cases hrun : scRun (fun p' => P (pre ++ p')) (fun _ => 2) [] (add θ₁ (mul lam θ₂)) q with
    | none =>
      rw [hcon (none : Option Unit) (fun q₂ => by rw [crP1_eq m Y _ _ _ _ _ _ P AV VH lam pre q q₂ hq, hrun]),
        hzero, Nat.zero_mul]
      exact Nat.zero_le _
    | some f₁ =>
      by_cases hchk : f₁ = add (mul (eqPoly ρ₁ q) (AV (pre ++ q)).1)
          (mul lam (mul (eqPoly ρ₂ q) (AV (pre ++ q)).2))
      · rw [hcon (some ()) (fun q₂ => by
          rw [crP1_eq m Y _ _ _ _ _ _ P AV VH lam pre q q₂ hq, hrun]
          exact ite_eq_left hchk)]
        refine crG_sound S hS Y hT P VH g b e M D hg hg' G₁ G₂ q (AV (pre ++ q)) (pre ++ q) ?_
        rintro ⟨h₁, h₂⟩
        simp only [live, drop_append_eq pre q _ rfl, hrun] at hdead
        apply of_decide_eq_false hdead
        rw [crTerms1_evalMle, mle_eqTab ρ₁ q (by omega), mle_eqTab ρ₂ q (by omega), hchk, h₁, h₂]
      · rw [hcon (none : Option Unit) (fun q₂ => by
          rw [crP1_eq m Y _ _ _ _ _ _ P AV VH lam pre q q₂ hq, hrun]
          exact ite_eq_right hchk), hzero, Nat.zero_mul]
        exact Nat.zero_le _

include hS hg hg' in
/-- **Soundness of the claim reduction.**  If either claim `Σ_t eq(ρⱼ, t) Σ_y Gⱼ(y) H(y, t) = θⱼ`
is false, then for every prover strategy the challenges `λ :: τ ++ γ :: ys` on which the
reduction outputs a true claim `H̃(ys ++ τ) = v_h`, followed by any continuation `g`, count at
most `((2m + 2Y + 2 + e) |S|^(…+b) M + |S|^(…+b) D) / |S|`. -/
theorem crRun_sound (m : Nat) (ρ₁ ρ₂ : List F) (hρ₁ : ρ₁.length = m) (hρ₂ : ρ₂.length = m)
    (G₁ G₂ : Nat → F) (θ₁ θ₂ : F) (AV : List F → F × F) (pre : List F)
    (hfalse : ¬ (θ₁ = hSum m Y ρ₁ G₁ hT ∧ θ₂ = hSum m Y ρ₂ G₂ hT)) :
    cntR S (fun p => outCnt g (crRun m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH pre (p.drop pre.length)) p)
        pre (1 + (m + (1 + Y))) * S.length
      ≤ (1 + (m * 2 + (1 + (Y * 2 + e)))) * S.length ^ (1 + (m + (1 + (Y + b)))) * M
        + S.length ^ (1 + (m + (1 + (Y + b)))) * D := by
  rw [cntR_append_len]
  let live : List F → Bool := fun p =>
    decide (add θ₁ (mul (p.getD pre.length zero) θ₂)
      = add (hSum m Y ρ₁ G₁ hT) (mul (p.getD pre.length zero) (hSum m Y ρ₂ G₂ hT)))
  refine seq_count S live _ pre 1 (m + (1 + (Y + b))) 1 (m * 2 + (1 + (Y * 2 + e))) M D ?_ ?_ ?_
  · have := one_step_count S (fun p => if live p then 1 else 0) pre
      (fun l => decide (add θ₁ (mul l θ₂) = add (hSum m Y ρ₁ G₁ hT) (mul l (hSum m Y ρ₂ G₂ hT)))) 1
      (lin_agree_le S hS _ _ _ _ hfalse)
      (fun l => by simp [live])
    simpa using Nat.mul_le_mul_right S.length this
  · intro q _
    refine Nat.le_trans (cntR_le_const S _ (S.length ^ b * M) (m + (1 + Y)) _
      (fun _ _ => outCnt_le g _ hg _ _)) (Nat.le_of_eq ?_)
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  · intro q hq hdead
    obtain ⟨l, rfl⟩ : ∃ l, q = [l] := by
      match q, hq with
      | [l], _ => exact ⟨l, rfl⟩
    have hcon : cntR S (fun p => outCnt g (crRun m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH pre (p.drop pre.length)) p)
        (pre ++ [l]) (m + (1 + Y)) = cntR S (fun p => outCnt g (crP1 m Y ρ₁ ρ₂ G₁ G₂ θ₁ θ₂ P AV VH l
          (pre ++ [l]) (p.drop (pre ++ [l]).length)) p) (pre ++ [l]) (m + (1 + Y)) := by
      refine cntR_congr S _ _ _ _ (fun q₂ _ => ?_)
      rw [List.append_assoc, drop_append_eq pre ([l] ++ q₂) _ rfl, ← List.append_assoc,
        drop_append_eq (pre ++ [l]) q₂ _ rfl]
      rfl
    rw [hcon]
    refine crP1_sound S hS Y hT P VH g b e M D hg hg' m ρ₁ ρ₂ hρ₁ hρ₂ G₁ G₂ θ₁ θ₂ AV l (pre ++ [l]) ?_
    rw [crTerms1_cubeSum]
    intro h
    simp only [live, getD_snoc_eq pre l zero _ rfl] at hdead
    exact absurd h (of_decide_eq_false hdead)

end Reduce

open Dsig.BinField

/-! ## 9. Transport along a field isomorphism, and the lift -/

/-- `ψ` preserves `0`, `1`, `+` and `·`. -/
structure IsRingHom {F K : Type} [CommRingOps F] [CommRingOps K] (ψ : F → K) : Prop where
  map_zero : ψ zero = zero
  map_one : ψ one = one
  map_add : ∀ a b, ψ (add a b) = add (ψ a) (ψ b)
  map_mul : ∀ a b, ψ (mul a b) = mul (ψ a) (ψ b)

section Transport

variable {F K : Type} [LawfulCommRing F] [LawfulCommRing K]

theorem IsRingHom.map_neg {ψ : F → K} (hψ : IsRingHom ψ) (a : F) : ψ (neg a) = neg (ψ a) := by
  apply add_right_cancel (c := ψ a)
  rw [← hψ.map_add, add_left_neg, add_left_neg, hψ.map_zero]

theorem IsRingHom.map_sub {ψ : F → K} (hψ : IsRingHom ψ) (a b : F) : ψ (sub a b) = sub (ψ a) (ψ b) := by
  rw [sub_eq_add_neg, hψ.map_add, hψ.map_neg, ← sub_eq_add_neg]

theorem IsRingHom.map_natToRing {ψ : F → K} (hψ : IsRingHom ψ) : ∀ n : Nat, ψ (natToRing n) = natToRing n
  | 0 => hψ.map_zero
  | n + 1 => by
    show ψ (add one (natToRing n)) = add one (natToRing n)
    rw [hψ.map_add, hψ.map_one, IsRingHom.map_natToRing hψ n]

theorem IsRingHom.map_sumR {ψ : F → K} (hψ : IsRingHom ψ) {α : Type} (f : α → F) :
    ∀ l : List α, ψ (DovetailBitLift.sumR (l.map f)) = DovetailBitLift.sumR (l.map fun x => ψ (f x))
  | [] => hψ.map_zero
  | a :: l => by
    show ψ (add (f a) (DovetailBitLift.sumR (l.map f))) = add (ψ (f a)) _
    rw [hψ.map_add, IsRingHom.map_sumR hψ f l]

theorem IsRingHom.map_eqPt {ψ : F → K} (hψ : IsRingHom ψ) :
    ∀ (r : List F) (x : List Bool), ψ (DovetailBitLift.eqPt r x) = DovetailBitLift.eqPt (r.map ψ) x
  | [], _ => hψ.map_one
  | _ :: _, [] => hψ.map_one
  | a :: r, b :: x => by
    show ψ (mul (if b then a else sub one a) (DovetailBitLift.eqPt r x))
      = mul (if b then ψ a else sub one (ψ a)) (DovetailBitLift.eqPt (r.map ψ) x)
    rw [hψ.map_mul, IsRingHom.map_eqPt hψ r x]
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [hψ.map_sub, hψ.map_one]
    · rfl

end Transport

section Cube

variable {R : Type} [LawfulCommRing R]

theorem sumR_append : ∀ (l₁ l₂ : List R),
    DovetailBitLift.sumR (l₁ ++ l₂) = add (DovetailBitLift.sumR l₁) (DovetailBitLift.sumR l₂)
  | [], l₂ => (zero_add _).symm
  | a :: l₁, l₂ => by
    show add a (DovetailBitLift.sumR (l₁ ++ l₂)) = add (add a _) _
    rw [sumR_append l₁ l₂, add_assoc]

/-- A sum over `[0, 2^n)` is the sum over the Boolean cube in little-endian order. -/
theorem sumTo_cube (f : Nat → R) : ∀ n,
    sumTo f (2 ^ n) = DovetailBitLift.sumR ((DovetailBitLift.cube n).map fun x => f (bitIndex x))
  | 0 => by
    show add zero (f 0) = add (f 0) zero
    rw [zero_add, add_zero]
  | n + 1 => by
    rw [two_pow_succ', sumTo_double, sumTo_cube (fun j => f (2 * j)) n,
      sumTo_cube (fun j => f (2 * j + 1)) n]
    simp only [DovetailBitLift.cube, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map]
    rw [sumR_append]
    congr 2
    · refine List.map_congr_left (fun x _ => ?_)
      show f (2 * bitIndex x) = f ((if false then 1 else 0) + 2 * bitIndex x)
      simp
    · refine List.map_congr_left (fun x _ => ?_)
      show f (2 * bitIndex x + 1) = f ((if true then 1 else 0) + 2 * bitIndex x)
      simp only [ite_true]; rw [Nat.add_comm]

theorem eqTab_bitIndex : ∀ (rs : List R) (x : List Bool), x.length = rs.length →
    eqTab rs (bitIndex x) = DovetailBitLift.eqPt rs x
  | [], [], _ => by show (if bitIndex [] = 0 then one else zero) = one; rfl
  | r :: rs, b :: x, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    show mul (if bitIndex (b :: x) % 2 = 0 then sub one r else r) (eqTab rs (bitIndex (b :: x) / 2))
      = mul (if b then r else sub one r) (DovetailBitLift.eqPt rs x)
    have e2 : bitIndex (b :: x) / 2 = bitIndex x := by
      show ((if b then 1 else 0) + 2 * bitIndex x) / 2 = _
      cases b <;> simp <;> omega
    rw [e2, eqTab_bitIndex rs x h]
    cases b
    · show mul (if ((0 : Nat) + 2 * bitIndex x) % 2 = 0 then _ else _) _ = _
      rw [ite_eq_left (by omega)]; rfl
    · show mul (if ((1 : Nat) + 2 * bitIndex x) % 2 = 0 then _ else _) _ = _
      rw [ite_eq_right (by omega)]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem natToRing_toNat (b : Bool) : (natToRing b.toNat : R) = bitVal b := by
  cases b
  · rfl
  · show add one zero = one; exact add_zero _

/-- The extension of a bit table at `pt` is the binary claim `Σ_x eq(pt, x) H(x)` of the lift. -/
theorem mle_bits_eq_claim (H : Nat → Bool) (pt : List R) :
    mle (fun x => bitVal (H x)) pt
      = DovetailBitLift.sumR ((DovetailBitLift.cube pt.length).map fun x =>
          mul (natToRing (H (bitIndex x)).toNat) (DovetailBitLift.eqPt pt x)) := by
  rw [mle_eq_sum, sumTo_cube]
  congr 1
  refine List.map_congr_left (fun x hx => ?_)
  rw [eqTab_bitIndex pt x (DovetailBitLift.length_of_mem_cube hx), natToRing_toNat, mul_comm]

end Cube

/-- **Transport.**  A ring hom `ψ : F → K φ` carries the claim `H̃(pt) = v` on a bit table to
the binary claim of the lift: `binClaim φ (ψ pt) H = ψ v`. -/
theorem transport_claim {F : Type} [LawfulCommRing F] (φ : Modulus GF2) (ψ : F → K φ)
    (hψ : IsRingHom ψ) (H : Nat → Bool) (pt : List F) :
    ψ (mle (fun x => bitVal (H x)) pt)
      = DovetailBitLift.binClaim φ (pt.map ψ) (fun x => (H (bitIndex x)).toNat) := by
  rw [mle_bits_eq_claim, hψ.map_sumR]
  unfold DovetailBitLift.binClaim
  rw [List.length_map]
  congr 1
  refine List.map_congr_left (fun x _ => ?_)
  rw [hψ.map_mul, hψ.map_natToRing, hψ.map_eqPt]

/-- An injective `ψ` reflects falsity: a false claim stays false in `K φ`. -/
theorem transport_false {F : Type} [LawfulCommRing F] (φ : Modulus GF2) (ψ : F → K φ)
    (hψ : IsRingHom ψ) (hinj : ∀ a b, ψ a = ψ b → a = b) (H : Nat → Bool) (pt : List F) (v : F)
    (hfalse : v ≠ mle (fun x => bitVal (H x)) pt) :
    DovetailBitLift.binClaim φ (pt.map ψ) (fun x => (H (bitIndex x)).toNat) ≠ ψ v := by
  rw [← transport_claim φ ψ hψ H pt]
  exact fun h => hfalse (hinj _ _ h).symm

/-! ### Chunks and the lift stage -/

/-- Split a point into chunks of the widths `ws`. -/
def chunk {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | w :: ws, l => l.take w :: chunk ws (l.drop w)

theorem flatten_chunk {α : Type} : ∀ (ws : List Nat) (l : List α), l.length = ws.sum →
    (chunk ws l).flatten = l
  | [], l, h => by simp at h; simp [chunk, h]
  | w :: ws, l, h => by
    simp only [List.sum_cons] at h
    simp only [chunk, List.flatten_cons]
    rw [flatten_chunk ws (l.drop w) (by simp; omega), List.take_append_drop]

theorem map_length_chunk {α : Type} : ∀ (ws : List Nat) (l : List α), l.length = ws.sum →
    (chunk ws l).map List.length = ws
  | [], _, _ => rfl
  | w :: ws, l, h => by
    simp only [List.sum_cons] at h
    simp only [chunk, List.map_cons]
    rw [map_length_chunk ws (l.drop w) (by simp; omega)]
    simp; omega

theorem length_chunk {α : Type} : ∀ (ws : List Nat) (l : List α), (chunk ws l).length = ws.length
  | [], _ => rfl
  | _ :: ws, l => by simp [chunk, length_chunk ws]

section Lift

variable {F : Type} [LawfulCommRing F] {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **The lift stage's verifier** on the final claim `H̃(pt) = v`: the point has the committed
table's width, `C'` is canonical (coefficients `< p`), of degree `≤ k(d-1)` (`k` chunks of
widths `ws`), passes the parity check `(C' mod 2) mod φ = ψ v`, and the outgoing linear claim
`Σ_x U(x) Π_j ℓ_j(x_j; ξ) = C'(ξ)` on the committed bits holds at `ξ`. -/
def liftAccept (φ : Modulus GF2) (ψ : F → K φ) (p : Nat) (ws : List Nat) (H : Nat → Bool)
    (pt : List F) (v : F) (C' : List Nat) (ξ : E) : Bool :=
  decide (pt.length = ws.sum ∧ (∀ c ∈ C', c < p) ∧
    C'.length ≤ ws.length * (φ.low.length - 1) + 1 ∧
    DovetailBitLift.reduce2phi φ C' = ψ v ∧
    DovetailBitLift.linClaim φ ξ (chunk ws (pt.map ψ)) (fun x => (H (bitIndex x)).toNat) = DovetailBitLift.evN ξ C')

/-- **The lift stage is sound**: for a false claim `H̃(pt) = v`, an injective ring hom `ψ`, and
`ℕ → E` injective below `p` with the no-wrap bound, at most `k(d-1)` points `ξ` of `SE` accept. -/
theorem lift_stage_count (φ : Modulus GF2) (ψ : F → K φ) (hψ : IsRingHom ψ)
    (hinj : ∀ a b, ψ a = ψ b → a = b) (p : Nat)
    (hinjE : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (ws : List Nat) (hp : 2 ^ ws.sum * φ.low.length ^ (ws.length - 1) < p)
    (H : Nat → Bool) (pt : List F) (v : F) (hfalse : v ≠ mle (fun x => bitVal (H x)) pt)
    (C' : List Nat) (SE : List E) (hSE : SE.Nodup) :
    (SE.filter (liftAccept φ ψ p ws H pt v C')).length ≤ ws.length * (φ.low.length - 1) := by
  by_cases hpre : pt.length = ws.sum ∧ (∀ c ∈ C', c < p) ∧
      C'.length ≤ ws.length * (φ.low.length - 1) + 1 ∧ DovetailBitLift.reduce2phi φ C' = ψ v
  · obtain ⟨hlen, hcanon, hdeg, hpar⟩ := hpre
    have hlen' : (pt.map ψ).length = ws.sum := by rw [List.length_map, hlen]
    have hml := map_length_chunk ws (pt.map ψ) hlen'
    have hk := length_chunk ws (pt.map ψ)
    have hs := DovetailBitLift.lift_sound φ p hinjE (chunk ws (pt.map ψ))
      (fun x => (H (bitIndex x)).toNat) (fun x => Bool.toNat_le _)
      (by rw [hml, hk]; exact hp) (ψ v)
      (by rw [flatten_chunk ws _ hlen']; exact transport_false φ ψ hψ hinj H pt v hfalse)
      C' hcanon (by rw [hk]; exact hdeg) hpar SE hSE
    rw [hk] at hs
    refine Nat.le_trans (Dsig.Piop.Twist.length_filter_mono SE _ _ (fun ξ _ h => ?_)) hs
    unfold liftAccept at h
    exact decide_eq_true (of_decide_eq_true h).2.2.2.2
  · refine Nat.le_trans (Dsig.Piop.Twist.length_filter_mono SE _ (fun _ => false) (fun ξ _ h => ?_))
      (filter_false_len SE _)
    unfold liftAccept at h
    obtain ⟨h1, h2, h3, h4, _⟩ := of_decide_eq_true h
    exact absurd ⟨h1, h2, h3, h4⟩ hpre

end Lift

/-! ## 10. The output claim at a random point -/

section Top

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- The top layer's row weights: `eq(rd, row)` on the 1600 state rows (`eq_prefix_1600`). -/
def topW (rd : List F) (row : Nat) : F := if row < 1600 then eqTab rd row else zero

omit [DecidableEq F] in
theorem wsum_topW (m : Nat) (f : Nat → Nat → Bool) (ρ rd : List F) (hρ : ρ.length = m)
    (hrd : rd.length = 11) : wsum m 11 ρ (topW rd) (stTab m f) = mle (stTab m f) (ρ ++ rd) := by
  rw [mle_append_sum, hρ, hrd]
  unfold wsum
  refine sumTo_congr _ (fun row _ => ?_)
  rw [← sumTo_mul_left]
  refine sumTo_congr _ (fun i hi => ?_)
  rw [stTab_at m f i row hi]
  unfold topW
  by_cases h : row < 1600
  · simp only [h, ite_true]; field_alg
  · simp only [h, ite_false]; field_alg

omit [DecidableEq F] in
theorem bitVal_inj (a b : Bool) (h : (bitVal a : F) = bitVal b) : a = b := by
  have z : (zero : F) ≠ one := LawfulIntegralDomain.zero_ne_one
  cases a <;> cases b <;> simp only [bitVal, ite_true, ite_false, Bool.false_eq_true] at h
  · rfl
  · exact absurd h z
  · exact absurd h.symm z
  · rfl

/-- The top claim from the first `m + 11` challenges and the prover's claimed output value. -/
def topClaim (vout : List F → F) (m : Nat) (rtop : List F) : LClaim F :=
  ⟨rtop.take m, topW (rtop.drop m), vout rtop⟩

/-- **The random output point.**  If the computed outputs `f` and the claimed outputs `o` differ
somewhere, the top challenges on which the prover's value is a true claim about both are at
most an `(m + 11) / |S|` fraction. -/
theorem top_count (S : List F) (hS : S.Nodup) (m : Nat) (f o : Nat → Nat → Bool)
    (hdiff : ∃ i row, i < 2 ^ m ∧ row < 1600 ∧ f i row ≠ o i row) (vout : List F → F) :
    cntR S (fun p => if decide (holds m 11 (stTab m f) (topClaim vout m p)
        ∧ holds m 11 (stTab m o) (topClaim vout m p)) then 1 else 0) [] (m + 11) * S.length
      ≤ (m + 11) * S.length ^ (m + 11) := by
  obtain ⟨i, row, hi, hrow, hne⟩ := hdiff
  have hne' : ∃ x, x < 2 ^ (m + 11) ∧
      (fun x => sub (stTab m f x) (stTab m o x) : Nat → F) x ≠ zero := by
    refine ⟨i + 2 ^ m * row, ?_, ?_⟩
    · have : 2 ^ m * row + 2 ^ m ≤ 2 ^ m * 2 ^ 11 := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.pow_add]; omega
    · show sub (stTab m f _) (stTab m o _) ≠ zero
      rw [stTab_at m f i row hi, stTab_at m o i row hi, ite_eq_left hrow, ite_eq_left hrow]
      exact fun h => hne (bitVal_inj _ _ (LawfulCommRing.eq_of_sub_eq_zero h))
  have hz := mle_zero_count S hS _ (m + 11) hne'
  rw [filter_length_eq_cntR] at hz
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cntR_mono S _ _ _ [] (fun q hq => ?_))) hz
  simp only [List.nil_append]
  by_cases hb : holds m 11 (stTab m f) (topClaim vout m q) ∧ holds m 11 (stTab m o) (topClaim vout m q)
  · have hρ : (q.take m).length = m := by simp; omega
    have hrd : (q.drop m).length = 11 := by simp; omega
    have h1 := hb.1
    have h2 := hb.2
    unfold holds topClaim at h1 h2
    simp only [] at h1 h2
    rw [wsum_topW m f _ _ hρ hrd, List.take_append_drop] at h1
    rw [wsum_topW m o _ _ hρ hrd, List.take_append_drop] at h2
    have : mle (fun x => sub (stTab m f x) (stTab m o x) : Nat → F) q = zero := by
      rw [mle_sub, ← h1, ← h2, sub_self]
    simp [hb, this]
  · simp [hb]

end Top

theorem sum_flatMap_cons_map {α : Type} (f : List α → Nat) (T : List (List α)) : ∀ L : List α,
    ((L.flatMap fun r => T.map (r :: ·)).map f).sum = (L.map fun r => (T.map fun q => f (r :: q)).sum).sum
  | [] => rfl
  | a :: L => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_flatMap_cons_map f T L, List.map_map]
    rfl

/-- Counting over `S^n` is summing over the challenge tuples. -/
theorem cntR_eq_sum_tuples {α : Type} (S : List α) : ∀ (n : Nat) (f : List α → Nat),
    cntR S f [] n = ((tuples S n).map f).sum
  | 0, f => by simp [cntR, tuples]
  | n + 1, f => by
    show (S.map fun r => cntR S f ([] ++ [r]) n).sum = _
    have h : ∀ r, cntR S f ([] ++ [r]) n = ((tuples S n).map fun q => f (r :: q)).sum := fun r => by
      rw [cntR_shift, cntR_eq_sum_tuples S n]
      simp
    rw [List.map_congr_left (fun r _ => h r)]
    show _ = ((S.flatMap fun r => (tuples S n).map (r :: ·)).map f).sum
    rw [sum_flatMap_cons_map]


/-! ## 11. The whole verifier and its soundness -/

/-- A prover strategy: every message is a function of the challenges drawn before it. -/
structure Prover (F : Type) where
  /-- The claimed output value at the random output point. -/
  vout : List F → F
  /-- Every sum-check round message. -/
  poly : List F → UniPoly F
  /-- A layer's three side values. -/
  vals : List F → F × F × F
  /-- The claim reduction's `(a₁, a₂)`. -/
  avals : List F → F × F
  /-- The claim reduction's final value `v_h`. -/
  vh : List F → F
  /-- The lift polynomial `C'`. -/
  lift : List F → List Nat

section Main

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

theorem gkrRun_pt (m n : Nat) (rcAt : Nat → Nat → F) (wnext : List F → F → Nat → F)
    (P : List F → UniPoly F) (E : List F → F × F × F) :
    ∀ (L k : Nat) (pre : List F) (c c' : LClaim F) (q : List F), c.pt.length = m →
      L * (m + n + 1) ≤ q.length → gkrRun m n rcAt wnext P E k L pre c q = some c' → c'.pt.length = m
  | 0, _, _, c, c', _, hc, _, h => by cases h; exact hc
  | L + 1, k, pre, c, c', q, hc, hq, h => by
    unfold gkrRun at h
    split at h
    · cases h
    · rename_i c₁ h₁
      have hq' : m + n + 1 ≤ q.length := by rw [Nat.succ_mul] at hq; omega
      refine gkrRun_pt m n rcAt wnext P E L (k + 1) _ c₁ c' _ ?_ ?_ h
      · exact layerStep_pt m n _ wnext _ _ c c₁ _ (by simp; omega) h₁
      · simp only [List.length_drop]; rw [Nat.succ_mul] at hq; omega

/-- The claim reduction of the two boundary claims: the output claim `c₀` on the cells (and
public bits) `outSlot`, the input claim `cL` on `inSlot`, each with its public share moved to the
right-hand side. -/
def crOf (m Y : Nat) (inSlot outSlot : Nat → Option Nat) (inPub outPub : Nat → Nat → Bool)
    (pr : Prover F) (c₀ cL : LClaim F) (pre q : List F) : Option (List F × F) :=
  crRun m Y c₀.pt cL.pt (gWeights outSlot c₀.w) (gWeights inSlot cL.w)
    (sub c₀.v (pubShift m outSlot outPub c₀.pt c₀.w)) (sub cL.v (pubShift m inSlot inPub cL.pt cL.w))
    pr.poly pr.avals pr.vh pre q

/-- **The binary-field verifier**, on challenges `cs`: the random output point (`m + 11`), 24
GKR layers of Keccak-f[1600] (`24 · (m + 12)`), and the claim reduction (`2 + m + Y`). Returns the
single claim `H̃(pt) = v` it leaves on the committed table. -/
def verifyBinary (m Y : Nat) (inSlot outSlot : Nat → Option Nat) (inPub outPub : Nat → Nat → Bool)
    (pr : Prover F) (cs : List F) : Option (List F × F) :=
  match gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24
      (cs.take (m + 11)) (topClaim pr.vout m (cs.take (m + 11)))
      ((cs.drop (m + 11)).take (24 * (m + 11 + 1))) with
  | none => none
  | some cL => crOf m Y inSlot outSlot inPub outPub pr (topClaim pr.vout m (cs.take (m + 11))) cL
      (cs.take (m + 11 + 24 * (m + 11 + 1))) (cs.drop (m + 11 + 24 * (m + 11 + 1)))

/-- **The whole verifier**: the binary-field verifier, then the lift at `ξ ∈ E` against the
committed bits `H`. -/
def accepts {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (φ : Modulus GF2) (ψ : F → K φ)
    (p : Nat) (ws : List Nat) (m Y : Nat) (inSlot outSlot : Nat → Option Nat)
    (inPub outPub : Nat → Nat → Bool) (H : Nat → Bool) (pr : Prover F) (cs : List F) (ξ : E) : Bool :=
  match verifyBinary m Y inSlot outSlot inPub outPub pr cs with
  | none => false
  | some r => liftAccept φ ψ p ws H r.1 r.2 (pr.lift cs) ξ

/-- The number of field challenges: `(m + 11) + 24 (m + 12) + (2 + m + Y)`. -/
def binLen (m Y : Nat) : Nat := (m + 11) + (24 * (m + 11 + 1) + (1 + (m + (1 + Y))))

/-- The field-side error numerator: the output point, 24 layers, the claim reduction. -/
def binErr (m Y : Nat) : Nat :=
  (m + 11) + (24 * (3 * (m + 11) + 2) + (1 + (m * 2 + (1 + (Y * 2 + 0)))))

theorem binErr_eq (m Y : Nat) : binErr m Y = 75 * m + 2 * Y + 853 := by unfold binErr; omega

theorem binLen_eq (m Y : Nat) : binLen m Y = 26 * m + Y + 301 := by unfold binLen; omega

theorem filter_accepts_eq {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (φ : Modulus GF2)
    (ψ : F → K φ) (p : Nat) (ws : List Nat) (m Y : Nat) (inSlot outSlot : Nat → Option Nat)
    (inPub outPub : Nat → Nat → Bool) (H : Nat → Bool) (pr : Prover F) (SE : List E) (cs : List F) :
    (SE.filter (accepts φ ψ p ws m Y inSlot outSlot inPub outPub H pr cs)).length
      = outCnt (fun p' r => (SE.filter (liftAccept φ ψ p ws H r.1 r.2 (pr.lift p'))).length)
          (verifyBinary m Y inSlot outSlot inPub outPub pr cs) cs := by
  unfold accepts outCnt
  cases verifyBinary m Y inSlot outSlot inPub outPub pr cs with
  | none =>
    have : SE.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
    simp only []
    rw [this]; rfl
  | some r => rfl

theorem verifyBinary_split (m Y : Nat) (inSlot outSlot : Nat → Option Nat)
    (inPub outPub : Nat → Nat → Bool) (pr : Prover F) (q₀ q₁ q₂ : List F)
    (h₀ : q₀.length = m + 11) (h₁ : q₁.length = 24 * (m + 11 + 1)) :
    verifyBinary m Y inSlot outSlot inPub outPub pr (q₀ ++ q₁ ++ q₂) =
      match gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24
          q₀ (topClaim pr.vout m q₀) q₁ with
      | none => none
      | some cL => crOf m Y inSlot outSlot inPub outPub pr (topClaim pr.vout m q₀) cL (q₀ ++ q₁) q₂ := by
  unfold verifyBinary
  have e1 : (q₀ ++ q₁ ++ q₂).take (m + 11) = q₀ := by
    rw [List.append_assoc]; exact take_append_eq _ _ _ h₀
  have e2 : ((q₀ ++ q₁ ++ q₂).drop (m + 11)).take (24 * (m + 11 + 1)) = q₁ := by
    rw [List.append_assoc, drop_append_eq _ _ _ h₀]; exact take_append_eq _ _ _ h₁
  have e3 : (q₀ ++ q₁ ++ q₂).take (m + 11 + 24 * (m + 11 + 1)) = q₀ ++ q₁ :=
    take_append_eq _ _ _ (by simp [h₀, h₁])
  have e4 : (q₀ ++ q₁ ++ q₂).drop (m + 11 + 24 * (m + 11 + 1)) = q₂ :=
    drop_append_eq _ _ _ (by simp [h₀, h₁])
  rw [e1, e2, e3, e4]

/-- **Soundness of the binary half of the Dovetail ML-DSA aggregate.**  Let `F` be an integral
domain of characteristic two, `ψ : F → K φ = GF(2)[X]/(φ)` an injective ring hom, `E` an
integral domain in which `ℕ → E` is injective below `p` with the no-wrap bound for the chunk
widths `ws`.  Let the committed bit table `H` (record `i` at `y + 2^Y i`) and the public bits
`inPub`, `outPub` fix every instance's input and output state through `inSlot`, `outSlot`, and
let some instance's output not be `keccakF` of its input.  Then for every prover strategy, the
pairs of field challenges `cs ∈ S^binLen` and lift points `ξ ∈ SE` on which every stage
accepts are at most a `binErr / |S| + k(d-1) / |SE|` fraction of all pairs (`k = |ws|`,
`d = deg φ`; `binErr = 75 m + 2 Y + 853`). -/
theorem binary_dovetail_sound (h2 : add (one : F) one = zero) (S : List F) (hS : S.Nodup)
    {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (SE : List E) (hSE : SE.Nodup)
    (φ : Modulus GF2) (ψ : F → K φ) (hψ : IsRingHom ψ) (hinj : ∀ a b, ψ a = ψ b → a = b)
    (p : Nat) (hinjE : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (ws : List Nat) (hp : 2 ^ ws.sum * φ.low.length ^ (ws.length - 1) < p)
    (m Y : Nat) (inSlot outSlot : Nat → Option Nat) (inPub outPub : Nat → Nat → Bool)
    (hin : ∀ row y, row < 1600 → inSlot row = some y → y < 2 ^ Y)
    (hout : ∀ row y, row < 1600 → outSlot row = some y → y < 2 ^ Y)
    (H : Nat → Bool)
    (hbad : ∃ i, i < 2 ^ m ∧
      keccakF (ofBits (stateOf Y inSlot inPub H i)) ≠ ofBits (stateOf Y outSlot outPub H i))
    (pr : Prover F) :
    ((tuples S (binLen m Y)).map fun cs =>
        (SE.filter (accepts φ ψ p ws m Y inSlot outSlot inPub outPub H pr cs)).length).sum * S.length
      ≤ binErr m Y * S.length ^ binLen m Y * SE.length
        + S.length ^ binLen m Y * (ws.length * (φ.low.length - 1) * S.length) := by
  rw [← cntR_eq_sum_tuples]
  -- names
  let N := m + 11
  let G := 24 * (m + 11 + 1)
  let C := 1 + (m + (1 + Y))
  let eC := 1 + (m * 2 + (1 + (Y * 2 + 0)))
  let M := SE.length
  let Dl := ws.length * (φ.low.length - 1) * S.length
  let inS : Nat → Nat → Bool := stateOf Y inSlot inPub H
  let outS : Nat → Nat → Bool := stateOf Y outSlot outPub H
  let Vt : Nat → Nat → F := fun k => stTab m (fun i => gkrState keccakRCgkr (inS i) k)
  let fAll : List F → Nat := fun cs =>
    (SE.filter (accepts φ ψ p ws m Y inSlot outSlot inPub outPub H pr cs)).length
  let gE : List F → List F × F → Nat := fun p' r =>
    (SE.filter (liftAccept φ ψ p ws H r.1 r.2 (pr.lift p'))).length
  let crCnt : List F → List F → LClaim F → Nat := fun q p' cL =>
    cntR S (fun p₂ => outCnt gE (crOf m Y inSlot outSlot inPub outPub pr (topClaim pr.vout m q) cL p'
      (p₂.drop p'.length)) p₂) p' C
  -- the lift and the claim reduction
  have hgE : ∀ p' r, gE p' r ≤ S.length ^ 0 * M := fun p' r => by
    simp only [Nat.pow_zero, Nat.one_mul, gE, M]; exact List.length_filter_le _ _
  have hgE' : ∀ p' r, r.2 ≠ mle (fun x => bitVal (H x)) r.1 →
      gE p' r * S.length ≤ 0 * S.length ^ 0 * M + S.length ^ 0 * Dl := fun p' r hr => by
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Dl, gE]
    exact Nat.mul_le_mul_right _
      (lift_stage_count φ ψ hψ hinj p hinjE ws hp H r.1 r.2 hr (pr.lift p') SE hSE)
  have hcr : ∀ q p' cL, (topClaim pr.vout m q).pt.length = m → cL.pt.length = m →
      ¬ (holds m 11 (stTab m outS) (topClaim pr.vout m q) ∧ holds m 11 (stTab m inS) cL) →
      crCnt q p' cL * S.length ≤ eC * S.length ^ C * M + S.length ^ C * Dl := by
    intro q p' cL h₀ hL hno
    have := crRun_sound S hS Y (fun x => bitVal (H x)) pr.poly pr.vh gE 0 0 M Dl hgE hgE' m
      _ _ h₀ hL (gWeights outSlot (topClaim pr.vout m q).w) (gWeights inSlot cL.w)
      (sub (topClaim pr.vout m q).v (pubShift m outSlot outPub (topClaim pr.vout m q).pt (topClaim pr.vout m q).w))
      (sub cL.v (pubShift m inSlot inPub cL.pt cL.w)) pr.avals p' (by
        rintro ⟨h₁, h₂⟩
        apply hno
        refine ⟨?_, ?_⟩
        · show _ = wsum m 11 _ _ _
          rw [wsum_stateOf m Y outSlot outPub H hout, ← h₁]; field_alg
        · show _ = wsum m 11 _ _ _
          rw [wsum_stateOf m Y inSlot inPub H hin, ← h₂]; field_alg)
    exact this
  have hcrle : ∀ q p' cL, crCnt q p' cL ≤ S.length ^ C * M := fun q p' cL =>
    Nat.le_trans (cntR_le_const S _ M C p' (fun _ _ => outCnt_le gE M (fun p' r => by
      simpa using hgE p' r) _ _)) (Nat.le_of_eq (Nat.mul_comm _ _))
  -- the stages
  rw [show binLen m Y = N + (G + C) from rfl, cntR_append_len]
  let liveTop : List F → Bool := fun q =>
    decide (holds m 11 (Vt 0) (topClaim pr.vout m q) ∧ holds m 11 (stTab m outS) (topClaim pr.vout m q))
  have key := seq_count S liveTop (fun q => cntR S fAll q (G + C)) [] N (G + C) N
    (24 * (3 * (m + 11) + 2) + eC) M Dl ?h1 ?hg ?hg'
  · refine Nat.le_trans key (Nat.le_of_eq ?_)
    rfl
  case h1 =>
    obtain ⟨i, hi, hne⟩ := hbad
    have hdiff : ∃ i row, i < 2 ^ m ∧ row < 1600 ∧
        gkrState keccakRCgkr (inS i) 0 row ≠ outS i row := by
      refine ⟨i, ?_⟩
      apply Classical.byContradiction
      intro hno
      apply hne
      rw [← gkrState_zero_keccakF]
      exact ofBits_congr _ _ (fun n hn => Classical.byContradiction (fun h => hno ⟨n, hi, hn, h⟩))
    exact top_count S hS m _ outS hdiff pr.vout
  case hg =>
    intro q _
    refine Nat.le_trans (cntR_le_const S fAll M (G + C) _ (fun _ _ => List.length_filter_le _ _))
      (Nat.le_of_eq (Nat.mul_comm _ _))
  case hg' =>
    intro q hq hdead
    simp only [List.nil_append] at hdead ⊢
    have hpt0 : (topClaim pr.vout m q).pt.length = m := by
      show (q.take m).length = m; simp; omega
    -- the count after the output point, as the GKR's count with the claim reduction after it
    have hsplit : cntR S fAll q (G + C) = cntR S (fun p' =>
        match gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24 q
          (topClaim pr.vout m q) (p'.drop q.length) with
        | none => 0
        | some cL => crCnt q p' cL) q G := by
      rw [cntR_append_len]
      refine cntR_congr S _ _ G q (fun q₁ hq₁ => ?_)
      rw [drop_append_eq q q₁ _ rfl]
      cases hrun : gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24 q
          (topClaim pr.vout m q) q₁ with
      | none =>
        show _ = 0
        have := cntR_const S 0 C (q ++ q₁)
        rw [Nat.zero_mul] at this
        rw [← this]
        refine cntR_congr S _ _ C _ (fun q₂ _ => ?_)
        show fAll _ = 0
        simp only [fAll]
        rw [filter_accepts_eq, verifyBinary_split m Y inSlot outSlot inPub outPub pr q q₁ q₂ hq hq₁,
          hrun]
        rfl
      | some cL =>
        show _ = crCnt q (q ++ q₁) cL
        refine cntR_congr S _ _ C _ (fun q₂ _ => ?_)
        simp only [fAll]
        rw [filter_accepts_eq, verifyBinary_split m Y inSlot outSlot inPub outPub pr q q₁ q₂ hq hq₁,
          hrun, drop_append_eq (q ++ q₁) q₂ _ rfl]
    rw [hsplit]
    by_cases h0 : holds m 11 (Vt 0) (topClaim pr.vout m q)
    · -- the output claim on the committed table is false: every continuation is dead
      have hout0 : ¬ holds m 11 (stTab m outS) (topClaim pr.vout m q) := by
        intro h; simp [liveTop, h0, h] at hdead
      have hd := dead_count S (fun p' =>
          match gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24 q
            (topClaim pr.vout m q) (p'.drop q.length) with
          | none => 0
          | some cL => crCnt q p' cL) q G (eC * S.length ^ C * M + S.length ^ C * Dl) (fun q₁ hq₁ => by
        rw [drop_append_eq q q₁ _ rfl]
        cases hrun : gkrRun m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK pr.poly pr.vals 0 24 q
            (topClaim pr.vout m q) q₁ with
        | none => simp
        | some cL =>
          have hL := gkrRun_pt m 11 _ wnextK pr.poly pr.vals 24 0 q _ cL q₁ hpt0 (by omega) hrun
          exact hcr q (q ++ q₁) cL hpt0 hL (fun h => hout0 h.1))
      refine Nat.le_trans hd ?_
      have e : S.length ^ G * (eC * S.length ^ C * M + S.length ^ C * Dl)
          = eC * S.length ^ (G + C) * M + S.length ^ (G + C) * Dl := by
        rw [Nat.pow_add S.length G C, Nat.mul_add]
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      rw [e]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_add_left _ _))) _
    · -- the GKR starts from a false claim
      have hK : keccakRCgkr.length = 24 := keccakRCgkr_length
      have := gkr_sound S hS m 11 (fun k => rcTab (keccakRCgkr.getD k 0)) wnextK Vt
        (fun k => sideTab m (fun i => gkrState keccakRCgkr (inS i) (k + 1))) 24
        (fun k i row hk hi _ => by
          show stTab m (fun i => gkrState keccakRCgkr (inS i) k) _ = _
          rw [show (fun i => gkrState keccakRCgkr (inS i) k)
              = (fun i => roundB (gkrState keccakRCgkr (inS i) (k + 1)) (keccakRCgkr.getD k 0)) from
            funext (fun i => gkrState_succ _ _ k (by omega))]
          exact keccak_layer_rel h2 m _ _ i row hi)
        (fun k rs β _ hrs => keccak_next h2 m _ rs β hrs)
        pr.poly pr.vals (crCnt q) C eC M Dl (fun p' cL => hcrle q p' cL)
        (fun p' cL hL hf => hcr q p' cL hpt0 hL (fun h => hf (by
          have e : Vt 24 = stTab m inS := by
            show stTab m (fun i => gkrState keccakRCgkr (inS i) 24) = _
            rw [← hK]; simp only [gkrState_len]
          rw [e]; exact h.2)))
        24 0 q (topClaim pr.vout m q) rfl hpt0 h0
      exact this

end Main


/-! ## 12. Completeness at the level of the identities -/

section Complete

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

omit [DecidableEq F] in
/-- **The honest layer.**  For a true claim: the sum-check starts from a true sum, the true side
values pass the final check, and the claim they hand on (at any `rs`, `β`) is true. -/
theorem layer_complete (m n : Nat) (rcT : Nat → F) (wnext : List F → F → Nat → F)
    (V S0 S1 S2 Vn : Nat → F)
    (hrel : ∀ i row, i < 2 ^ m → row < 2 ^ n →
      V (i + 2 ^ m * row) = add (add (add (S0 (i + 2 ^ m * row)) (S2 (i + 2 ^ m * row)))
        (mul (S1 (i + 2 ^ m * row)) (S2 (i + 2 ^ m * row)))) (rcT row))
    (hnext : ∀ (rs : List F) (β : F), rs.length = m + n →
      wsum m n (rs.take m) (wnext (rs.drop m) β) Vn
        = add (mle S0 rs) (mul β (add (mle S1 rs) (mul β (mle S2 rs)))))
    (c : LClaim F) (hpt : c.pt.length = m) (htrue : holds m n V c) :
    sub c.v (shiftOf n c.w rcT) = cubeSum (layerTerms m c.pt c.w S0 S1 S2) (m + n) ∧
    (∀ rs : List F, rs.length = m + n →
      evalMle (layerTerms m c.pt c.w S0 S1 S2) rs
        = mul (mul (eqPoly c.pt (rs.take m)) (mle c.w (rs.drop m)))
            (add (add (mle S0 rs) (mle S2 rs)) (mul (mle S1 rs) (mle S2 rs)))) ∧
    (∀ (rs : List F) (β : F), rs.length = m + n →
      holds m n Vn ⟨rs.take m, wnext (rs.drop m) β,
        add (mle S0 rs) (mul β (add (mle S1 rs) (mul β (mle S2 rs))))⟩) := by
  refine ⟨?_, fun rs hrs => ?_, fun rs β hrs => (hnext rs β hrs).symm⟩
  · unfold holds at htrue
    rw [htrue, wsum_add_rc m n c.pt hpt c.w (fun x => add (add (S0 x) (S2 x)) (mul (S1 x) (S2 x)))
      rcT V hrel, layer_cubeSum]
    field_alg
  · rw [layer_evalMle, eqF_mle m c.pt rs hpt (by omega), wF_mle m c.w rs (by omega)]

omit [DecidableEq F] in
/-- **The honest claim reduction.**  For true claims: phase 1 starts from a true sum for every
`λ`; the true `(Ã₁(τ), Ã₂(τ))` pass its final check; phase 2 starts from a true sum for every
`γ`; and the true `H̃(ys ++ τ)` passes its final check. -/
theorem cr_complete (m Y : Nat) (ρ₁ ρ₂ : List F) (hρ₁ : ρ₁.length = m) (hρ₂ : ρ₂.length = m)
    (G₁ G₂ hT : Nat → F) (θ₁ θ₂ : F)
    (htrue : θ₁ = hSum m Y ρ₁ G₁ hT ∧ θ₂ = hSum m Y ρ₂ G₂ hT) :
    (∀ lam : F, add θ₁ (mul lam θ₂) = cubeSum (crTerms1 ρ₁ ρ₂ (aTab Y G₁ hT) (aTab Y G₂ hT) lam) m) ∧
    (∀ (lam : F) (τ : List F), τ.length = m →
      evalMle (crTerms1 ρ₁ ρ₂ (aTab Y G₁ hT) (aTab Y G₂ hT) lam) τ
        = add (mul (eqPoly ρ₁ τ) (mle (aTab Y G₁ hT) τ))
            (mul lam (mul (eqPoly ρ₂ τ) (mle (aTab Y G₂ hT) τ)))) ∧
    (∀ (γ : F) (τ : List F), add (mle (aTab Y G₁ hT) τ) (mul γ (mle (aTab Y G₂ hT) τ))
        = cubeSum (crTerms2 G₁ G₂ (hTau Y hT τ) γ) Y) ∧
    (∀ (γ : F) (τ ys : List F), ys.length = Y →
      evalMle (crTerms2 G₁ G₂ (hTau Y hT τ) γ) ys
        = mul (add (mle G₁ ys) (mul γ (mle G₂ ys))) (mle hT (ys ++ τ))) := by
  refine ⟨fun lam => ?_, fun lam τ hτ => ?_, fun γ τ => ?_, fun γ τ ys hys => ?_⟩
  · rw [crTerms1_cubeSum, htrue.1, htrue.2]; rfl
  · rw [crTerms1_evalMle, mle_eqTab ρ₁ τ (by omega), mle_eqTab ρ₂ τ (by omega)]
  · rw [crTerms2_cubeSum, mle_aTab, mle_aTab]
  · rw [crTerms2_evalMle, mle_hTau Y hT τ ys hys]

end Complete

/-! ## 13. Falsifiers -/

/-- The round's embedding needs chi's linear term: the gate `a + b·c` (dropping the `+ c` that
the NOT contributes) is not `a ⊕ (¬b ∧ c)` at `(a, b, c) = (0, 0, 1)`, while `a + c + b·c` is
chi at every input over `GF(2)`. -/
#tooth tooth_chi_needs_linear_term :
    (bitVal (false ^^ (!false && true)) : GF2) ≠ add (bitVal false) (mul (bitVal false) (bitVal true)) ∧
    ∀ a b c : Bool, (bitVal (a ^^ (!b && c)) : GF2) =
      add (add (bitVal a) (bitVal c)) (mul (bitVal b) (bitVal c)) := by
  refine ⟨by decide, fun a b c => chi_embed rfl a b c⟩

/-- The claim reduction needs its random `λ`.  Two false claims `θ₁ = T₁ + δ`, `θ₂ = T₂ - δ`
cancel in the unweighted sum: with `λ` fixed to `1`, phase 1 starts from a TRUE sum, so an
honest run of everything that follows accepts with a true final claim although both incoming
claims are false. -/
#tooth tooth_claim_reduction_needs_lambda :
    ∀ {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (m : Nat) (ρ₁ ρ₂ : List F) (A₁ A₂ : Nat → F) (δ : F),
      δ ≠ zero →
      add (sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m)) δ ≠ sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m) ∧
      sub (sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m)) δ ≠ sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m) ∧
      add (add (sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m)) δ)
          (mul one (sub (sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m)) δ))
        = cubeSum (crTerms1 ρ₁ ρ₂ A₁ A₂ one) m := by
  intro F _ _ m ρ₁ ρ₂ A₁ A₂ δ hδ
  refine ⟨fun h => hδ ?_, fun h => hδ ?_, ?_⟩
  · have e : δ = sub (add (sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m)) δ)
        (sumTo (fun t => mul (eqTab ρ₁ t) (A₁ t)) (2 ^ m)) := by field_alg
    rw [e, h, sub_self]
  · have e : δ = sub (sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m))
        (sub (sumTo (fun t => mul (eqTab ρ₂ t) (A₂ t)) (2 ^ m)) δ) := by field_alg
    rw [e, h, sub_self]
  · rw [crTerms1_cubeSum]; field_alg

/-! ## 14. The hypotheses of the soundness theorem are satisfiable -/

/-- `X^4 + X + 1`. -/
def phi4 : Modulus GF2 := DovetailBitLift.phi4

/-- The constants `GF(2) → GF(2)[X]/(X^4+X+1)` are an injective ring hom: the transport
hypotheses of `binary_dovetail_sound` hold (with `F = GF(2)`, of characteristic two, and
`E = Fp61` through `fp61_natToRing_inj`). -/
theorem gf2_const_hom :
    IsRingHom (fun c : GF2 => red phi4 (Pol.C c)) ∧
      (∀ a b : GF2, red phi4 (Pol.C a) = red phi4 (Pol.C b) → a = b) ∧
      add (one : GF2) one = zero := by
  refine ⟨⟨?_, ?_, fun a b => ?_, fun a b => ?_⟩, fun a b h => ?_, rfl⟩
  · show red phi4 (Pol.C zero) = zero; rw [Pol.C_zero, red_zero]
  · show red phi4 (Pol.C one) = one; rw [Pol.C_one, red_one]
  · show red phi4 (Pol.C (add a b)) = add _ _; rw [Pol.C_add, red_add]
  · show red phi4 (Pol.C (mul a b)) = mul _ _; rw [Pol.C_mul, red_mul]
  · have h10 : red phi4 (Pol.C (true : GF2)) ≠ red phi4 (Pol.C (false : GF2)) := by decide
    cases a <;> cases b
    · rfl
    · exact absurd h.symm h10
    · exact absurd h h10
    · rfl

#assert_std_axioms add_self_of_char2 bitVal_xor chi_embed roundB_embed srcs_lt bitVal_eB
  mle_eq_sum sumTo_eqTab eqTab_append mle_low mle_high mle_append_sum cntR_append_len cntR_shift
  filter_length_eq_cntR seq_count dead_count horner2_agree_le lin_agree_le sumcheck_terms_count
  mle_eqTab eqF_valid wF_valid layer_cubeSum layer_evalMle eqF_mle wF_mle wsum_add_rc layer_sound
  gkrRun_succ layerStep_pt gkr_sound keccak_layer_rel sideT_adjoint sideTab_eq_sideLin wsum_sideT
  keccak_next gkrState_succ gkrState_len gkrState_zero_keccakF wsum_stateOf mle_aTab mle_hTau
  crP2_sound crG_sound crP1_sound crRun_sound transport_claim transport_false flatten_chunk
  map_length_chunk lift_stage_count wsum_topW top_count cntR_eq_sum_tuples gkrRun_pt binErr_eq
  binLen_eq filter_accepts_eq verifyBinary_split binary_dovetail_sound layer_complete cr_complete
  tooth_chi_needs_linear_term tooth_claim_reduction_needs_lambda gf2_const_hom

end Dsig.Crypto.BinaryGkrDovetail
