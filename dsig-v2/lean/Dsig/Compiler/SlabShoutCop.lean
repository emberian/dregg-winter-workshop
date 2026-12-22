import Dsig.Spine.CoinRed
import Dsig.Compiler.SlabPiopSound

/-!
# `Dsig.Compiler.SlabShoutCop` — `SelfShoutZkCo` as a coprocessor with coins

One read-only lookup column (`SelfShoutCo` with binary address digits): an arena of `2^d` entries
of 64 bits on segment `sA` (entry `k`'s bit `b` at `b + 64 k`, `6 + d` variables) and `nQ ≤ 2^ln`
queries on segment `sQ` (query `i`'s value bit `b` at `128 i + b`, its address bit `a` at
`128 i + 64 + a`, `7 + ln` variables). The defect of value bit `b` of query `i` (`shoutDefect`) is
the value bit minus the arena's extension in the address at the query's address bits,
`Σ_k T(b + 64 k) eq(α(i), k)`; on Boolean address bits that is the entry they name.

The receiver (`shoutRed`), as `self_shout.rs` runs it:

1. the point `τ = (τ_j, τ_i)` (`6 + ln` challenges) and the prover's read value `v` (tag `0`):
   `v` is claimed to be `val~(τ)` (a linear claim on `sQ`, carried) and to be
   `Σ_k T~(τ_j, k) E(k)` with `E(k) = Σ_i eq(τ_i, i) [i < nQ] eq(α(i), k)`;
2. the degree-2 sum-check over the `d` address variables (tag `1`), ending in the prover's
   `t = T~(τ_j, r_k)` (the arena's point claim, carried) and `e = E~(r_k)` (tag `2`);
3. the degree-`(d + 1)` product sum-check of `E~(r_k) = Σ_i eq(τ_i, i) [i < nQ] Π_m R_m(i)`,
   `R_m(i) = α_m(i) r_m + (1 - α_m(i)) (1 - r_m)` (tag `3`), ending in the prover's values
   `R_m~(r_i)` (tag `4`), each a linear claim on the address bits of `sQ`;
4. the `1 + d` linear claims on `sQ` to one point (`Dsig.Spine.CoinRed.linRed`, tags `5`, `6`).

* `shoutColCop`, `shoutColCop_sound`: error `((6 + ln) + 2d + (d + 1) ln + d + 2 (7 + ln)) / |S|`.
* `shoutColCop_fits`: two claims, on `sA` at `6 + d` coordinates and on `sQ` at `7 + ln`.
* `shoutCol_lookup`: on Boolean tables the relation is the lookup: every value bit is the bit of
  the arena entry the address bits name.
* `shoutCops`, `shout_holds_of_relation`: one coprocessor per column of a plan; their relations on
  tables of committed bits at `P.arenaPos`, `P.valPos`, `P.addrPos` give `ShoutHolds c P wTable`.
-/

namespace Dsig.Compiler.SlabShoutCop

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabPiopSound
open Dsig.Piop Dsig.Category Dsig.Spine Dsig.BinField
open Dsig.Piop.Twist hiding mle
open Dsig.Spine.DeployedSpineSound Dsig.Spine.IntMulSound Dsig.Spine.CoinRed
open CommRingOps LawfulCommRing

set_option autoImplicit false

section Column

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-! ## The tables of one column -/

/-- Query `i`'s address bits as a point: `Qt(128 i + 64 + a)`, `a < d`. -/
def addrPt (d : Nat) (Qt : Nat → R) (i : Nat) : List R :=
  (List.range d).map fun a => Qt (128 * i + 64 + a)

/-- The query guard `[i < nQ]`. -/
def qLive (nQ i : Nat) : R := if i < nQ then one else zero

/-- The defect of value bit `x % 64` of query `x / 64`. -/
def shoutDefect (d nQ : Nat) (T Qt : Nat → R) : Nat → R := fun x =>
  mul (qLive nQ (x / 64)) (sub (Qt (128 * (x / 64) + x % 64))
    (sumTo (fun k => mul (T (x % 64 + 64 * k)) (eqTab (addrPt d Qt (x / 64)) k)) (2 ^ d)))

/-- The weight of the read claim `val~(τ) = v` on `sQ`. -/
def valW (nQ : Nat) (τ : List R) : Nat → R := fun y =>
  if y % 128 < 64 then mul (eqTab τ (y % 128 + 64 * (y / 128))) (qLive nQ (y / 128)) else zero

/-- The arena bound at `τ_j` in the bit variables, as a table in the address. -/
def arenaAt (T : Nat → R) (τj : List R) : Nat → R := fun k => Twist.mle (fun b => T (b + 64 * k)) τj

/-- `eq(τ_i, i) [i < nQ]`. -/
def eqLive (nQ : Nat) (τi : List R) : Nat → R := fun i => mul (eqTab τi i) (qLive nQ i)

/-- `E(k) = Σ_i eq(τ_i, i) [i < nQ] eq(α(i), k)`. -/
def readMass (d ln nQ : Nat) (Qt : Nat → R) (τi : List R) : Nat → R := fun k =>
  sumTo (fun i => mul (eqLive nQ τi i) (eqTab (addrPt d Qt i) k)) (2 ^ ln)

/-- `R_m(i) = α_m(i) r + (1 - α_m(i)) (1 - r)`. -/
def digitTab (Qt : Nat → R) (m : Nat) (r : R) : Nat → R := fun i =>
  add (mul (Qt (128 * i + 64 + m)) r) (mul (sub one (Qt (128 * i + 64 + m))) (sub one r))

/-- The weight of the claim `R_m~(r_i) = ρ_m` on `sQ`, as the linear claim
`(2 r - 1) α_m~(r_i) = ρ_m - (1 - r)`. -/
def addrW (m : Nat) (ri : List R) (r : R) : Nat → R := fun y =>
  if y % 128 = 64 + m then mul (sub (add r r) one) (eqTab ri (y / 128)) else zero

/-- Context after the read value: `(τ, v)`. -/
abbrev Ctx1 (R : Type) := List R × R
/-- Context after the address sum-check: `((τ, v), r_k, t)`. -/
abbrev Ctx2 (R : Type) := Ctx1 R × List R × R

/-- The side claims carried through the address sum-check: `τ` has `6 + ln` coordinates and the
read claim `val~(τ) = v` holds. -/
def ok1 (ln nQ : Nat) (Qt : Nat → R) (x : Ctx1 R) : Bool :=
  decide (x.1.length = 6 + ln) && decide (ipk (7 + ln) (valW nQ x.1) Qt = x.2)

/-- The address sum-check's summand: `T~(τ_j, k) E(k)`. -/
def kTerms (d ln nQ : Nat) (T Qt : Nat → R) (x : Ctx1 R) : List (Term R) :=
  [(one, [Factor.full (arenaAt T (x.1.take 6)), Factor.full (readMass d ln nQ Qt (x.1.drop 6))])]

/-- The side claims carried through the product sum-check: those of `ok1`, `r_k` has `d`
coordinates, and the arena claim `T~(τ_j, r_k) = t` holds. -/
def ok2 (d ln nQ : Nat) (T Qt : Nat → R) (x : Ctx2 R) : Bool :=
  ok1 ln nQ Qt x.1 && decide (x.2.1.length = d) &&
    decide (Twist.mle T (x.1.1.take 6 ++ x.2.1) = x.2.2)

/-- The product sum-check's summand: `eq(τ_i, i) [i < nQ] Π_m R_m(i)`. -/
def prodTerms (d nQ : Nat) (Qt : Nat → R) (x : Ctx2 R) : List (Term R) :=
  [(one, Factor.full (eqLive nQ (x.1.1.drop 6)) ::
    (List.range d).map fun m => Factor.full (digitTab Qt m (x.2.1.getD m zero)))]

/-! ## The receiver -/

/-- Step 1: the read value `v` (tag `0`). -/
def readStep (ln : Nat) (o : Unit × List R) (msg : List R) : Option (Ctx1 R × R) :=
  if o.2.length = 6 + ln then some ((o.2, msg.headD zero), msg.headD zero) else none

/-- Step 2: the arena value `t` and the read mass `e` (tag `2`) against the address sum-check's
last claim `c' = t e`. -/
def massStep (d : Nat) (o : Ctx1 R × List R × R) (msg : List R) : Option (Ctx2 R × R) :=
  if decide (o.2.2 = mul (msg.getD 0 zero) (msg.getD 1 zero)) && decide (o.2.1.length = d)
  then some ((o.1, o.2.1, msg.getD 0 zero), msg.getD 1 zero) else none

/-- Step 3: the digit values `R_m~(r_i)` (tag `4`) against the product sum-check's last claim, and
the `1 + d` linear claims on `sQ` they leave beside the arena claim. -/
def digitStep (d ln nQ : Nat) (o : Ctx2 R × List R × R) (msg : List R) :
    Option ((List R × R) × LinClaims R) :=
  let τ := o.1.1.1
  let rk := o.1.2.1
  let ri := o.2.1
  if decide (o.2.2 = mul (Twist.mle (eqLive nQ (τ.drop 6)) ri)
        ((List.range d).foldr (fun m acc => mul (msg.getD m zero) acc) one)) &&
      decide (ri.length = ln) && decide (τ.length = 6 + ln) && decide (rk.length = d)
  then some ((τ.take 6 ++ rk, o.1.2.2), fun c =>
    if c = 0 then (valW nQ τ, o.1.1.2)
    else (addrW (c - 1) ri (rk.getD (c - 1) zero),
      sub (msg.getD (c - 1) zero) (sub one (rk.getD (c - 1) zero))))
  else none

/-- **The `SelfShoutZkCo` receiver** of one column on the tables `T` (arena) and `Qt` (queries),
which only its round-by-round state reads. -/
def shoutRed (d ln nQ : Nat) (T Qt : Nat → R) : Red R Unit ((List R × R) × (List R × R)) :=
  ((((((zeroRed (6 + ln) (fun _ => shoutDefect d nQ T Qt) (fun _ => true)).comp
    (Red.step 0 (readStep ln)
      (fun o => true && decide (o.2.length = 6 + ln) &&
        decide (Twist.mle (shoutDefect d nQ T Qt) o.2 = zero)))).comp
    (scRed 1 d (fun _ => 2) (kTerms d ln nQ T Qt) (ok1 ln nQ Qt))).comp
    (Red.step 2 (massStep d) (scOut d (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)))).comp
    (scRed 3 ln (fun _ => d + 1) (prodTerms d nQ Qt) (ok2 d ln nQ T Qt))).comp
    (Red.step 4 (digitStep d ln nQ) (scOut ln (prodTerms d nQ Qt) (ok2 d ln nQ T Qt)))).comp
    ((linRed (7 + ln) (1 + d) 5 6 Qt).frameL fun a => decide (Twist.mle T a.1 = a.2))

/-- The number of challenges. -/
def shoutN (d ln : Nat) : Nat := 6 + ln + 0 + d + 0 + ln + 0 + (1 + 0 + (7 + ln) + 0)

/-- The error numerator. -/
def shoutErr (d ln : Nat) : Nat := (6 + ln) + 2 * d + (d + 1) * ln + d + 2 * (7 + ln)

/-- The relation of one column: every value bit's defect is zero. -/
def ShoutColRel (d ln nQ sA sQ : Nat) (V : Nat → List Bool → R) : Prop :=
  ∀ x, x < 2 ^ (6 + ln) →
    shoutDefect d nQ (segTab (6 + d) (V sA)) (segTab (7 + ln) (V sQ)) x = zero

/-- **`SelfShoutZkCo` of one column as a coprocessor with coins**: the arena's point claim on `sA`
and the queries' point claim on `sQ`. -/
def shoutColCop (S : List R) (d ln nQ sA sQ : Nat) (Pr : Strat R) : CoinCop R (List R) :=
  redCop S (shoutN d ln) ((shoutRed d ln nQ (fun _ => zero) (fun _ => zero)).run Pr ())
    (fun b => decide (b.1.1.length = 6 + d) && decide (b.2.1.length = 7 + ln))
    (fun b => [(sA, (fitLen (6 + d) b.1.1, b.1.2)), (sQ, (fitLen (7 + ln) b.2.1, b.2.2))])
    [(sA, (List.replicate (6 + d) zero, zero)), (sQ, (List.replicate (7 + ln) zero, zero))]
    (ShoutColRel d ln nQ sA sQ)

/-! ## Sums and tables -/

omit [DecidableEq R] in
theorem sumTo_single (f : Nat → R) (j : Nat) : ∀ n, j < n → (∀ i, i < n → i ≠ j → f i = zero) →
    sumTo f n = f j
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hj, h => by
    show add (sumTo f n) (f n) = f j
    by_cases hjn : j = n
    · subst hjn
      rw [sumTo_eq_zero j (fun i hi => h i (by omega) (by omega)), zero_add]
    · rw [h n (by omega) (fun e => hjn e.symm), add_zero]
      exact sumTo_single f j n (by omega) (fun i hi hij => h i (by omega) hij)

omit [DecidableEq R] in
/-- The read claim's weight against the queries is the value bits' sum against `eq(τ, ·)`. -/
theorem ipk_valW (ln nQ : Nat) (Qt : Nat → R) (τ : List R) :
    ipk (7 + ln) (valW nQ τ) Qt =
      sumTo (fun x => mul (eqTab τ x) (mul (qLive nQ (x / 64)) (Qt (128 * (x / 64) + x % 64))))
        (2 ^ (6 + ln)) := by
  unfold ipk
  rw [show 2 ^ (7 + ln) = 128 * 2 ^ ln from Nat.pow_add 2 7 ln,
    show 2 ^ (6 + ln) = 64 * 2 ^ ln from Nat.pow_add 2 6 ln, sumTo_split _ 128, sumTo_split _ 64]
  refine sumTo_congr _ fun hi _ => ?_
  refine (sumTo_add_len _ 64 64).trans ?_
  have hz : sumTo (fun i => mul (valW nQ τ (64 + i + 128 * hi)) (Qt (64 + i + 128 * hi))) 64 =
      zero := sumTo_eq_zero _ fun i _ => by
    unfold valW
    rw [ite_eq_right (show ¬ ((64 + i + 128 * hi) % 128 < 64) by omega), LawfulCommRing.zero_mul]
  rw [hz, add_zero]
  refine sumTo_congr _ fun lo hlo => ?_
  have e1 : (lo + 128 * hi) % 128 = lo := by omega
  have e2 : (lo + 128 * hi) / 128 = hi := by omega
  have e3 : (lo + 64 * hi) / 64 = hi := by omega
  have e4 : (lo + 64 * hi) % 64 = lo := by omega
  unfold valW
  rw [e1, e2, e3, e4, ite_eq_left hlo, mul_assoc, Nat.add_comm (128 * hi) lo]

omit [DecidableEq R] in
/-- **The read claim.** At `τ`, the defects' extension is the read claim's value minus the
address sum-check's sum. -/
theorem mle_shoutDefect (d ln nQ : Nat) (T Qt : Nat → R) (τ : List R) (hτ : τ.length = 6 + ln)
    (v : R) :
    Twist.mle (shoutDefect d nQ T Qt) τ =
      sub (ipk (7 + ln) (valW nQ τ) Qt) (cubeSum (kTerms d ln nQ T Qt (τ, v)) d) := by
  have hsplit : shoutDefect d nQ T Qt = fun x =>
      sub (mul (qLive nQ (x / 64)) (Qt (128 * (x / 64) + x % 64)))
        (sumTo (fun k => mul (qLive nQ (x / 64))
          (mul (T (x % 64 + 64 * k)) (eqTab (addrPt d Qt (x / 64)) k))) (2 ^ d)) := by
    funext x
    unfold shoutDefect
    rw [LawfulCommRing.mul_sub, sumTo_mul_left']
  have hj : (τ.take 6).length = 6 := by rw [List.length_take, hτ]; omega
  have hi : (τ.drop 6).length = ln := by rw [List.length_drop, hτ]; omega
  rw [hsplit, Twist.mle_sub, ipk_valW]
  congr 1
  · rw [← Twist.sum_eq_mul_eq_mle τ, hτ]
  · rw [Twist.mle_sumTo (fun k x => mul (qLive nQ (x / 64))
      (mul (T (x % 64 + 64 * k)) (eqTab (addrPt d Qt (x / 64)) k))) τ (2 ^ d)]
    unfold kTerms
    rw [cubeSum_single]
    refine sumTo_congr _ fun k _ => ?_
    conv => lhs; rw [← List.take_append_drop 6 τ]
    rw [Twist.mle_append, hj]
    have hin : (fun hi => Twist.mle (fun lo => mul (qLive nQ ((lo + 2 ^ 6 * hi) / 64))
        (mul (T ((lo + 2 ^ 6 * hi) % 64 + 64 * k))
          (eqTab (addrPt d Qt ((lo + 2 ^ 6 * hi) / 64)) k))) (τ.take 6)) =
        fun hi => mul (mul (qLive nQ hi) (eqTab (addrPt d Qt hi) k)) (arenaAt T (τ.take 6) k) := by
      funext hi
      refine (Twist.mle_congr (τ.take 6) fun lo hlo => ?_).trans
        (Twist.mle_scale (mul (qLive nQ hi) (eqTab (addrPt d Qt hi) k))
          (fun lo => T (lo + 64 * k)) (τ.take 6))
      rw [hj] at hlo
      have e3 : (lo + 2 ^ 6 * hi) / 64 = hi := by
        rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
      have e4 : (lo + 2 ^ 6 * hi) % 64 = lo := by
        rw [show (2 : Nat) ^ 6 = 64 from rfl] at hlo ⊢; omega
      show _ = mul (mul (qLive nQ hi) (eqTab (addrPt d Qt hi) k)) (T (lo + 64 * k))
      rw [e3, e4, mul_comm (T (lo + 64 * k)), ← mul_assoc]
    refine (congrArg (fun g => Twist.mle g (τ.drop 6)) hin).trans ?_
    dsimp only
    rw [Twist.mle_scale_right, mul_comm]
    congr 1
    unfold readMass
    rw [← Twist.sum_eq_mul_eq_mle (τ.drop 6), hi]
    refine sumTo_congr _ fun i _ => ?_
    unfold eqLive
    rw [mul_assoc]

omit [DecidableEq R] in
theorem mle_arenaAt (T : Nat → R) (τj rk : List R) (h : τj.length = 6) :
    Twist.mle (arenaAt T τj) rk = Twist.mle T (τj ++ rk) := by
  rw [Twist.mle_append, h]
  rfl

omit [DecidableEq R] in
theorem eqPoints_range : ∀ (d : Nat) (f : Nat → R) (bs : List R), bs.length = d →
    eqPoints ((List.range d).map f) bs = prodTo (fun m => eqBit (f m) (bs.getD m zero)) d
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | d + 1, f, b :: bs, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, prodTo_succ_left]
    show mul (eqBit (f 0) b) (eqPoints ((List.range d).map (f ∘ Nat.succ)) bs) = _
    rw [eqPoints_range d (f ∘ Nat.succ) bs (by simpa using h)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Function.comp_def]

omit [DecidableEq R] in
/-- **The read mass.** At `r_k` the read mass is the product sum-check's sum. -/
theorem mle_readMass (d ln nQ : Nat) (Qt : Nat → R) (τv : Ctx1 R) (rk : List R) (t : R)
    (hrk : rk.length = d) :
    Twist.mle (readMass d ln nQ Qt (τv.1.drop 6)) rk = cubeSum (prodTerms d nQ Qt (τv, rk, t)) ln := by
  unfold readMass cubeSum
  rw [Twist.mle_sumTo (fun i k => mul (eqLive nQ (τv.1.drop 6) i) (eqTab (addrPt d Qt i) k)) rk]
  refine sumTo_congr _ fun i _ => ?_
  rw [Twist.mle_scale, Twist.mle_eqTab (addrPt d Qt i) rk (by simp [addrPt, hrk]), addrPt,
    eqPoints_range d _ rk hrk]
  show _ = add (mul one (mul (eqLive nQ (τv.1.drop 6) i) (prodAt _ i))) zero
  rw [add_zero, one_mul, prodAt_range]
  rfl

omit [DecidableEq R] in
theorem foldr_range_mul (f : Nat → R) : ∀ n,
    (List.range n).foldr (fun m acc => mul (f m) acc) one = prodTo f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, prodTo_succ_left]
    congr 1
    exact foldr_range_mul (fun m => f (m + 1)) n

omit [DecidableEq R] in
theorem evalMle_prodTerms (d nQ : Nat) (Qt : Nat → R) (x : Ctx2 R) (rs : List R) :
    evalMle (prodTerms d nQ Qt x) rs = mul (Twist.mle (eqLive nQ (x.1.1.drop 6)) rs)
      (prodTo (fun m => Twist.mle (digitTab Qt m (x.2.1.getD m zero)) rs) d) := by
  show add (mul one (mul (Twist.mle (eqLive nQ (x.1.1.drop 6)) rs) (prodMle _ rs))) zero = _
  rw [add_zero, one_mul, prodMle_range]
  rfl

omit [DecidableEq R] in
/-- The weight of a digit claim against the queries: `(2 r - 1)` times the address bit's
extension in the query variables. -/
theorem ipk_addrW (ln m : Nat) (hm : m < 64) (ri : List R) (hri : ri.length = ln) (r : R)
    (Qt : Nat → R) :
    ipk (7 + ln) (addrW m ri r) Qt =
      mul (sub (add r r) one) (Twist.mle (fun i => Qt (128 * i + 64 + m)) ri) := by
  unfold ipk
  rw [show 2 ^ (7 + ln) = 128 * 2 ^ ln from Nat.pow_add 2 7 ln, sumTo_split _ 128,
    ← Twist.sum_eq_mul_eq_mle ri, hri, ← sumTo_mul_left']
  refine sumTo_congr _ fun hi _ => ?_
  have hz : ∀ lo, lo < 128 → lo ≠ 64 + m →
      mul (addrW m ri r (lo + 128 * hi)) (Qt (lo + 128 * hi)) = zero := fun lo hlo hne => by
    unfold addrW
    rw [ite_eq_right (show ¬ ((lo + 128 * hi) % 128 = 64 + m) by omega), LawfulCommRing.zero_mul]
  rw [sumTo_single _ (64 + m) 128 (by omega) hz]
  unfold addrW
  rw [ite_eq_left (show (64 + m + 128 * hi) % 128 = 64 + m by omega),
    show (64 + m + 128 * hi) / 128 = hi by omega, mul_assoc,
    show 64 + m + 128 * hi = 128 * hi + 64 + m by omega]

omit [DecidableEq R] in
theorem eqBit_eq_affine (r A : R) : eqBit r A = add (sub one r) (mul (sub (add r r) one) A) := by
  have h0 : eqBit r zero = sub one r := by
    unfold eqBit
    rw [LawfulCommRing.mul_zero, zero_add, LawfulCommRing.sub_zero, mul_one]
  have h1 : eqBit r one = r := by
    unfold eqBit
    rw [mul_one, LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
  have h2 : sub r (sub one r) = sub (add r r) one := by
    rw [sub_eq_add_neg r, sub_eq_add_neg one, LawfulCommRing.neg_add, LawfulCommRing.neg_neg,
      add_comm (neg one) r, ← add_assoc, ← sub_eq_add_neg]
  rw [eqBit_affine_snd r A, h0, h1, h2, mul_comm A]

omit [DecidableEq R] in
theorem mle_digitTab (Qt : Nat → R) (m : Nat) (r : R) (ri : List R) :
    Twist.mle (digitTab Qt m r) ri = eqBit r (Twist.mle (fun i => Qt (128 * i + 64 + m)) ri) := by
  have h : digitTab Qt m r = fun i => eqBit r (Qt (128 * i + 64 + m)) :=
    funext fun i => eqBit_comm (Qt (128 * i + 64 + m)) r
  rw [h, Twist.mle_eqBit_col]

/-! ## The receiver is sound -/

/-- **`shoutRed` is sound**, from "every defect is zero" to the arena's and the queries' point
claims. -/
theorem shoutRed_sound (d ln nQ : Nat) (T Qt : Nat → R) (hd : d ≤ 64) :
    (shoutRed d ln nQ T Qt).Sound (fun _ => true && allZero (shoutDefect d nQ T Qt) (6 + ln))
      (fun b => decide (Twist.mle T b.1.1 = b.1.2) &&
        (decide (b.2.1.length = 7 + ln) && decide (b.2.2 = Twist.mle Qt b.2.1))) := by
  have h0 := zeroRed_sound (R := R) (6 + ln) (fun (_ : Unit) => shoutDefect d nQ T Qt)
    (fun _ => true)
  have h1 : (Red.step 0 (readStep (R := R) ln) (fun o => true && decide (o.2.length = 6 + ln) &&
      decide (Twist.mle (shoutDefect d nQ T Qt) o.2 = zero))).Sound
      (fun o => true && decide (o.2.length = 6 + ln) &&
        decide (Twist.mle (shoutDefect d nQ T Qt) o.2 = zero))
      (scIn d (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)) :=
    Red.step_sound _ _ _ _ fun o msg b hb hout => by
      obtain ⟨u, τ⟩ := o
      unfold readStep at hb
      split at hb
      · rename_i hτ
        obtain rfl := Option.some.inj hb
        simp only [scIn, ok1, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨⟨_, hv⟩, hc⟩ := hout
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hτ, ?_⟩
        rw [mle_shoutDefect d ln nQ T Qt τ hτ (msg.headD zero), hv, ← hc, LawfulCommRing.sub_self]
      · cases hb
  have h2 := scRed_sound (R := R) 1 d (fun _ => 2) (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)
    (fun _ t ht f hf => by
      simp only [kTerms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _)
    (fun _ t ht i => by
      simp only [kTerms, List.mem_singleton] at ht
      subst ht
      simp [termDeg, Factor.full])
  have h3 : (Red.step 2 (massStep (R := R) d) (scOut d (kTerms d ln nQ T Qt) (ok1 ln nQ Qt))).Sound
      (scOut d (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)) (scIn ln (prodTerms d nQ Qt) (ok2 d ln nQ T Qt)) :=
    Red.step_sound _ _ _ _ fun o msg b hb hout => by
      obtain ⟨x1, rk, c⟩ := o
      unfold massStep at hb
      split at hb
      · rename_i hc
        obtain rfl := Option.some.inj hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [scIn, ok2, ok1, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨⟨⟨⟨hτ, hv⟩, hrk⟩, hT⟩, he⟩ := hout
        simp only [scOut, ok1, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hτ, hv⟩, hrk⟩, ?_⟩
        have hj : (x1.1.take 6).length = 6 := by rw [List.length_take, hτ]; omega
        rw [hc.1, kTerms, evalMle_single, mle_arenaAt T _ rk hj,
          mle_readMass d ln nQ Qt x1 rk (msg.getD 0 zero) hrk, hT, ← he]
      · cases hb
  have h4 := scRed_sound (R := R) 3 ln (fun _ => d + 1) (prodTerms d nQ Qt) (ok2 d ln nQ T Qt)
    (fun _ t ht f hf => by
      simp only [prodTerms, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hf
      rcases hf with rfl | ⟨m, _, rfl⟩ <;> exact Factor.full_valid _)
    (fun _ t ht i => by
      simp only [prodTerms, List.mem_singleton] at ht
      subst ht
      unfold termDeg
      exact Nat.le_trans (List.length_filter_le _ _) (by simp))
  have h5 : (Red.step 4 (digitStep (R := R) d ln nQ)
      (scOut ln (prodTerms d nQ Qt) (ok2 d ln nQ T Qt))).Sound
      (scOut ln (prodTerms d nQ Qt) (ok2 d ln nQ T Qt))
      (fun ca => decide (Twist.mle T ca.1.1 = ca.1.2) &&
        (true && (linDefects (7 + ln) (1 + d) Qt ca.2).all fun c => decide (c = zero))) :=
    Red.step_sound _ _ _ _ fun o msg b hb hout => by
      obtain ⟨⟨⟨τ, v⟩, rk, t⟩, ri, c⟩ := o
      dsimp only [digitStep] at hb
      split at hb
      · rename_i hc
        obtain rfl := Option.some.inj hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hc, hri⟩, hτ⟩, hrk⟩ := hc
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hout
        obtain ⟨hT, hall⟩ := hout
        have hcl := fun (c' : Nat) (hc' : c' < 1 + d) => eq_of_sub_eq_zero (of_decide_eq_true (List.all_eq_true.mp hall _
            (List.mem_map.mpr ⟨c', List.mem_range.mpr hc', rfl⟩)))
        have hv : ipk (7 + ln) (valW nQ τ) Qt = v := hcl 0 (by omega)
        simp only [scOut, ok2, ok1, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨hτ, hv⟩, hrk⟩, hT⟩, hri⟩, ?_⟩
        rw [hc, evalMle_prodTerms, foldr_range_mul]
        congr 1
        refine prodTo_congr d fun m hm => ?_
        have hm' := hcl (m + 1) (by omega)
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hm'
        rw [ipk_addrW ln m (by omega) ri hri] at hm'
        show msg.getD m zero = Twist.mle (digitTab Qt m (rk.getD m zero)) ri
        rw [mle_digitTab, eqBit_eq_affine, hm', add_sub_cancel_left]
      · cases hb
  have h6 := Red.frameL_sound (linRed_sound (R := R) (7 + ln) (1 + d) 5 6 Qt)
    (fun a : List R × R => decide (Twist.mle T a.1 = a.2))
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound
    (Red.comp_sound h0 h1) h2) h3) h4) h5) h6

theorem shoutRed_degSum (d ln nQ : Nat) (T Qt : Nat → R) :
    degSum (shoutRed d ln nQ T Qt).deg 0 (shoutRed d ln nQ T Qt).N = shoutErr d ln := by
  have hS : ∀ {A B : Type} (t : Nat) (f : A → List R → Option B) (inA : A → Bool),
      degSum (Red.step (R := R) t f inA).deg 0 (Red.step (R := R) t f inA).N = 0 :=
    fun _ _ _ => rfl
  have hz : degSum (zeroRed (R := R) (6 + ln) (fun (_ : Unit) => shoutDefect d nQ T Qt)
      (fun _ => true)).deg 0 (zeroRed (R := R) (6 + ln) (fun (_ : Unit) => shoutDefect d nQ T Qt)
      (fun _ => true)).N = 6 + ln := by
    show degSum (fun _ => 1) 0 (6 + ln) = 6 + ln
    rw [degSum_const (fun _ => 1) 1 (6 + ln) 0 (fun _ _ => rfl), Nat.mul_one]
  have hk : degSum (scRed (R := R) 1 d (fun _ => 2) (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)).deg 0
      (scRed (R := R) 1 d (fun _ => 2) (kTerms d ln nQ T Qt) (ok1 ln nQ Qt)).N = 2 * d := by
    show degSum (fun _ => 2) 0 d = 2 * d
    rw [degSum_const (fun _ => 2) 2 d 0 (fun _ _ => rfl), Nat.mul_comm]
  have hp : degSum (scRed (R := R) 3 ln (fun _ => d + 1) (prodTerms d nQ Qt)
      (ok2 d ln nQ T Qt)).deg 0 (scRed (R := R) 3 ln (fun _ => d + 1) (prodTerms d nQ Qt)
      (ok2 d ln nQ T Qt)).N = (d + 1) * ln := by
    show degSum (fun _ => d + 1) 0 ln = (d + 1) * ln
    rw [degSum_const (fun _ => d + 1) (d + 1) ln 0 (fun _ _ => rfl), Nat.mul_comm]
  simp only [shoutRed, Red.comp_degSum, Red.frameL_degSum, linRed_degSum, hS, hz, hk, hp]
  unfold shoutErr
  omega

/-- **`SelfShoutZkCo` of one column is sound**, error `shoutErr d ln / |S|`. -/
theorem shoutColCop_sound (S : List R) (hS : S.Nodup) (d ln nQ sA sQ : Nat) (Pr : Strat R)
    (hd : d ≤ 64) :
    (shoutColCop S d ln nQ sA sQ Pr).Sound (shoutErr d ln) S.length := by
  unfold shoutColCop
  refine redCop_sound S hS _ _ _ _ _ _ (shoutErr d ln) Pr fun V hV => ?_
  refine ⟨shoutRed d ln nQ (segTab (6 + d) (V sA)) (segTab (7 + ln) (V sQ)),
    fun _ => true && allZero (shoutDefect d nQ (segTab (6 + d) (V sA)) (segTab (7 + ln) (V sQ)))
      (6 + ln), rfl, fun _ => rfl, ?_, ?_, Nat.le_of_eq (shoutRed_degSum d ln nQ _ _)⟩
  · cases h : allZero (shoutDefect d nQ (segTab (6 + d) (V sA)) (segTab (7 + ln) (V sQ))) (6 + ln)
    · rfl
    · exact absurd (fun x hx => (allZero_iff _ _).mp h x hx) hV
  · refine (shoutRed_sound d ln nQ _ _ hd).weaken (fun _ h => h) fun b hb => ?_
    obtain ⟨⟨z1, e1⟩, ⟨z2, e2⟩⟩ := b
    simp only [segTrue, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hb
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
    rw [mle_segTab (6 + d) (V sA) _ (fitLen_length _ _), fitLen_of_length h1] at h3
    rw [mle_segTab (7 + ln) (V sQ) _ (fitLen_length _ _), fitLen_of_length h2] at h4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h3, h2, h4.symm⟩

theorem shoutColCop_fits (S : List R) (d ln nQ sA sQ : Nat) (Pr : Strat R) (vars : Nat → Nat)
    (hA : vars sA = 6 + d) (hQ : vars sQ = 7 + ln) :
    (shoutColCop S d ln nQ sA sQ Pr).Fits vars 2 := by
  unfold shoutColCop
  apply redCop_fits
  · intro b
    refine ⟨rfl, fun sc hsc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl <;> simp [fitLen_length, hA, hQ]
  · refine ⟨rfl, fun sc hsc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl <;> simp [hA, hQ]

/-! ## Boolean tables -/

theorem natOfBits_succ_low (f : Nat → Bool) (d : Nat) :
    natOfBits (d + 1) f = (if f 0 then 1 else 0) + 2 * natOfBits d (fun i => f (i + 1)) := by
  have h := natOfBits_add f 1 d
  rw [Nat.add_comm 1 d] at h
  rw [h]
  have e : (fun i => f (1 + i)) = fun i => f (i + 1) := funext fun i => by rw [Nat.add_comm]
  rw [e]
  simp [natOfBits]

omit [DecidableEq R] in
/-- On Boolean address bits `eq(α, k)` is the indicator of the address they name. -/
theorem eqTab_bits : ∀ (d : Nat) (f : Nat → Bool) (k : Nat), k < 2 ^ d →
    eqTab ((List.range d).map fun a => (bitVal (f a) : R)) k = bitVal (decide (k = natOfBits d f))
  | 0, f, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    rfl
  | d + 1, f, k, hk => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show mul (if k % 2 = 1 then bitVal (f 0) else sub one (bitVal (f 0)))
      (eqTab ((List.range d).map fun a => (bitVal ((fun i => f (i + 1)) a) : R)) (k / 2)) = _
    rw [eqTab_bits d (fun i => f (i + 1)) (k / 2) (by rw [Nat.pow_succ] at hk; omega),
      natOfBits_succ_low]
    generalize natOfBits d (fun i => f (i + 1)) = N
    have hfac : (if k % 2 = 1 then bitVal (f 0) else sub one (bitVal (f 0)) : R) =
        bitVal (decide (k % 2 = if f 0 then 1 else 0)) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases f 0 <;>
        simp [h, bitVal, LawfulCommRing.sub_self, LawfulCommRing.sub_zero]
    rw [hfac, bitVal_mul, ← Bool.decide_and]
    congr 1
    apply decide_eq_decide.mpr
    by_cases h0 : f 0 = true
    · rw [ite_eq_left h0]; omega
    · rw [ite_eq_right h0]; omega

omit [DecidableEq R] in
theorem bitVal_inj (hne : (one : R) ≠ zero) {p q : Bool} (h : (bitVal p : R) = bitVal q) : p = q := by
  cases p <;> cases q
  · rfl
  · exact absurd h.symm hne
  · exact absurd h hne
  · rfl

omit [DecidableEq R] in
/-- On Boolean tables the defect of a live query's value bit is that bit minus the bit of the
arena entry its address bits name. -/
theorem shoutDefect_bits (d ln nQ sA sQ : Nat) (V : Nat → List Bool → R)
    (val addr arena : Nat → Nat → Bool)
    (harena : ∀ k b, k < 2 ^ d → b < 64 →
      segTab (6 + d) (V sA) (b + 64 * k) = bitVal (arena k b))
    (hval : ∀ q b, q < nQ → b < 64 → segTab (7 + ln) (V sQ) (128 * q + b) = bitVal (val q b))
    (haddr : ∀ q a, q < nQ → a < d →
      segTab (7 + ln) (V sQ) (128 * q + 64 + a) = bitVal (addr q a))
    (q b : Nat) (hq : q < nQ) (hb : b < 64) :
    shoutDefect d nQ (segTab (6 + d) (V sA)) (segTab (7 + ln) (V sQ)) (b + 64 * q) =
      sub (bitVal (val q b)) (bitVal (arena (natOfBits d (addr q)) b)) := by
  simp only [shoutDefect]
  rw [show (b + 64 * q) / 64 = q by omega, show (b + 64 * q) % 64 = b by omega, qLive,
    ite_eq_left hq, one_mul, hval q b hq hb]
  have hpt : addrPt d (segTab (7 + ln) (V sQ)) q = (List.range d).map fun a => bitVal (addr q a) :=
    List.map_congr_left fun a ha => haddr q a hq (List.mem_range.mp ha)
  rw [hpt]
  have hA := natOfBits_lt d (addr q)
  have hsum : sumTo (fun k => mul (segTab (6 + d) (V sA) (b + 64 * k))
      (eqTab ((List.range d).map fun a => (bitVal (addr q a) : R)) k)) (2 ^ d) =
      bitVal (arena (natOfBits d (addr q)) b) := by
    refine (sumTo_single _ (natOfBits d (addr q)) (2 ^ d) hA fun k hk hne' => ?_).trans ?_
    · rw [eqTab_bits d (addr q) k hk, decide_eq_false hne']
      exact LawfulCommRing.mul_zero _
    · rw [eqTab_bits d (addr q) _ hA, decide_eq_true rfl, harena _ b hA hb]
      exact mul_one _
  rw [hsum]

omit [DecidableEq R] in
/-- **On Boolean tables the relation is the lookup.** -/
theorem shoutCol_lookup (hne : (one : R) ≠ zero) (d ln nQ sA sQ : Nat) (V : Nat → List Bool → R)
    (val addr arena : Nat → Nat → Bool) (hnQ : nQ ≤ 2 ^ ln)
    (harena : ∀ k b, k < 2 ^ d → b < 64 →
      segTab (6 + d) (V sA) (b + 64 * k) = bitVal (arena k b))
    (hval : ∀ q b, q < nQ → b < 64 → segTab (7 + ln) (V sQ) (128 * q + b) = bitVal (val q b))
    (haddr : ∀ q a, q < nQ → a < d →
      segTab (7 + ln) (V sQ) (128 * q + 64 + a) = bitVal (addr q a))
    (hrel : ShoutColRel d ln nQ sA sQ V) :
    ∀ q, q < nQ → ∀ b, b < 64 → val q b = arena (natOfBits d (addr q)) b := by
  intro q hq b hb
  have hx : b + 64 * q < 2 ^ (6 + ln) := by
    rw [show 2 ^ (6 + ln) = 64 * 2 ^ ln from Nat.pow_add 2 6 ln]
    generalize 2 ^ ln = M at hnQ ⊢
    omega
  have h := hrel _ hx
  rw [shoutDefect_bits d ln nQ sA sQ V val addr arena harena hval haddr q b hq hb] at h
  exact bitVal_inj hne (eq_of_sub_eq_zero h)

end Column

/-! ## Every column of a plan -/

/-- The address bits of column `col`'s table. -/
def colBits (c : SlabCircuit) (P : SlabPlan) (col : Nat) : Nat :=
  (c.shoutTables.getD (P.columns.getD col (0, 0, [])).1 default).addrBits

/-- The number of queries of column `col`. -/
def colQueries (P : SlabPlan) (col : Nat) : Nat := (P.columns.getD col (0, 0, [])).2.2.length

/-- One `SelfShoutZkCo` per column: its query variables `lnOf col`, its segments `sAOf col` and
`sQOf col`, its prover strategy `Pr col`. -/
def shoutCops {R : Type} [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (c : SlabCircuit)
    (P : SlabPlan) (lnOf sAOf sQOf : Nat → Nat) (Pr : Nat → Strat R) : List (CoinCop R (List R)) :=
  (List.range P.columns.length).map fun col =>
    shoutColCop S (colBits c P col) (lnOf col) (colQueries P col) (sAOf col) (sQOf col) (Pr col)

/-- **The columns' relations give `ShoutHolds`.** Column `col`'s arena segment holds the committed
bits at `P.arenaPos col` and its query segment those at `P.valPos col` and `P.addrPos col`. -/
theorem shout_holds_of_relation {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (hne : (one : R) ≠ zero) (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64)
    (lnOf sAOf sQOf : Nat → Nat) (V : Nat → List Bool → R)
    (hnQ : ∀ col, col < P.columns.length → colQueries P col ≤ 2 ^ lnOf col)
    (harena : ∀ col, col < P.columns.length → ∀ k b, k < 2 ^ colBits c P col → b < 64 →
      segTab (6 + colBits c P col) (V (sAOf col)) (b + 64 * k) =
        bitVal (tableBit wTable (P.arenaPos col k b)))
    (hval : ∀ col, col < P.columns.length → ∀ q b, q < colQueries P col → b < 64 →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + b) = bitVal (tableBit wTable (P.valPos col q b)))
    (haddr : ∀ col, col < P.columns.length → ∀ q a, q < colQueries P col → a < colBits c P col →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + 64 + a) =
        bitVal (tableBit wTable (P.addrPos col q a)))
    (hrel : ∀ col, col < P.columns.length →
      ShoutColRel (colBits c P col) (lnOf col) (colQueries P col) (sAOf col) (sQOf col) V) :
    ShoutHolds c P wTable := by
  intro col t hcol decl hdecl q hq b hb
  obtain ⟨hc, _⟩ := List.getElem?_eq_some_iff.mp hcol
  have ht : P.columns.getD col (0, 0, []) = t := by
    rw [List.getD_eq_getElem?_getD, hcol]
    rfl
  have hbits : colBits c P col = decl.addrBits := by
    unfold colBits
    rw [ht, List.getD_eq_getElem?_getD, hdecl]
    rfl
  have hqn : colQueries P col = t.2.2.length := by
    unfold colQueries
    rw [ht]
  have h := shoutCol_lookup hne (colBits c P col) (lnOf col) (colQueries P col) (sAOf col)
    (sQOf col) V (fun q b => tableBit wTable (P.valPos col q b))
    (fun q a => tableBit wTable (P.addrPos col q a)) (fun k b => tableBit wTable (P.arenaPos col k b))
    (hnQ col hc) (harena col hc) (hval col hc) (haddr col hc) (hrel col hc) q
    (hqn ▸ hq) b hb
  rw [hbits] at h
  exact h

/-- The column's table and its address bits, when the column names a declared table. -/
theorem colBits_of_lt (c : SlabCircuit) (P : SlabPlan) (col : Nat) (hcol : col < P.columns.length)
    (hT : (P.columns.getD col (0, 0, [])).1 < c.shoutTables.length) :
    P.columns[col]? = some (P.columns.getD col (0, 0, [])) ∧
      c.shoutTables[(P.columns.getD col (0, 0, [])).1]? =
        some (c.shoutTables.getD (P.columns.getD col (0, 0, [])).1 default) := by
  refine ⟨?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcol]
    rfl
  · generalize (P.columns.getD col (0, 0, [])).1 = j at hT ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hT]
    rfl

/-- **On tables of committed bits at the plan's positions, `ShoutHolds` gives every column's
relation.** -/
theorem shout_relation_of_holds {R : Type} [LawfulIntegralDomain R] [DecidableEq R]
    (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64)
    (lnOf sAOf sQOf : Nat → Nat) (V : Nat → List Bool → R)
    (hcolT : ∀ col, col < P.columns.length →
      (P.columns.getD col (0, 0, [])).1 < c.shoutTables.length)
    (harena : ∀ col, col < P.columns.length → ∀ k b, k < 2 ^ colBits c P col → b < 64 →
      segTab (6 + colBits c P col) (V (sAOf col)) (b + 64 * k) =
        bitVal (tableBit wTable (P.arenaPos col k b)))
    (hval : ∀ col, col < P.columns.length → ∀ q b, q < colQueries P col → b < 64 →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + b) = bitVal (tableBit wTable (P.valPos col q b)))
    (haddr : ∀ col, col < P.columns.length → ∀ q a, q < colQueries P col → a < colBits c P col →
      segTab (7 + lnOf col) (V (sQOf col)) (128 * q + 64 + a) =
        bitVal (tableBit wTable (P.addrPos col q a)))
    (hholds : ShoutHolds c P wTable) :
    ∀ col, col < P.columns.length →
      ShoutColRel (colBits c P col) (lnOf col) (colQueries P col) (sAOf col) (sQOf col) V := by
  intro col hcol x _
  obtain ⟨ht, hdecl⟩ := colBits_of_lt c P col hcol (hcolT col hcol)
  have hxe : x = x % 64 + 64 * (x / 64) := by omega
  by_cases hq : x / 64 < colQueries P col
  · rw [hxe, shoutDefect_bits _ _ _ _ _ V (fun q b => tableBit wTable (P.valPos col q b))
      (fun q a => tableBit wTable (P.addrPos col q a))
      (fun k b => tableBit wTable (P.arenaPos col k b)) (harena col hcol) (hval col hcol)
      (haddr col hcol) _ _ hq (Nat.mod_lt x (by omega))]
    have h := hholds col _ ht _ hdecl (x / 64) hq (x % 64) (Nat.mod_lt x (by omega))
    show sub (bitVal (tableBit wTable (P.valPos col (x / 64) (x % 64))))
      (bitVal (tableBit wTable (P.arenaPos col (natOfBits (colBits c P col)
        fun a => tableBit wTable (P.addrPos col (x / 64) a)) (x % 64)))) = zero
    rw [h]
    exact LawfulCommRing.sub_self _
  · simp only [shoutDefect]
    rw [qLive, ite_eq_right hq]
    exact LawfulCommRing.zero_mul _

#assert_std_axioms sumTo_single ipk_valW mle_shoutDefect mle_arenaAt eqPoints_range mle_readMass
#assert_std_axioms foldr_range_mul evalMle_prodTerms ipk_addrW eqBit_eq_affine mle_digitTab
#assert_std_axioms shoutRed_sound shoutRed_degSum shoutColCop_sound shoutColCop_fits
#assert_std_axioms natOfBits_succ_low eqTab_bits bitVal_inj shoutDefect_bits shoutCol_lookup
#assert_std_axioms shout_holds_of_relation colBits_of_lt shout_relation_of_holds

end Dsig.Compiler.SlabShoutCop
