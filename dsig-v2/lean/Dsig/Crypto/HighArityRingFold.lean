-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.PikkuFoldSound
import Dsig.Tooth

/-!
One high-arity fold of a common evaluation of a relaxed Hadamard row.
The public verifier can replay the cubic from the public evaluations. The
opening check belongs to the private decider. Challenges are external coins.
The special-soundness experiment uses one anchor α and the M translates
α + eᵢ, with an exact integer projection on each edge. It makes no claim
that arbitrary independent Fiat–Shamir transcripts supply this tree.
-/
namespace Dsig.Crypto.HighArityRingFold

open Dsig.Crypto.TailExtraction
set_option autoImplicit false

abbrev Vec := Nat → Int

structure CyclotomicRingParams where
  d : Nat
  q : Nat
  B : Int
  challenge : Int
  cols : Nat
  rows : Nat

def Q1 : Nat := 2^61 - 139263

def radius (p : CyclotomicRingParams) (m : Nat) : Int := m * (p.challenge * p.B)

structure Allowed (p : CyclotomicRingParams) (m : Nat) : Prop where
  degree : p.d = 64 ∨ p.d = 256
  modulus : p.q = Q1
  shape : 0 < p.rows ∧ 0 < p.cols
  arity : 2 ≤ m ∧ m ≤ 1024
  hb : 0 ≤ p.B
  hc : 0 < p.challenge
  nowrap : radius p m * radius p m < (p.q : Int) / 2
  sis : radius p m + radius p m < (p.q : Int)

/-- Ring matrix in coefficient order and four linear forms at the shared point.
The fourth form opens a public coordinate. The other three are the A,B,C
evaluations of the row. -/
structure Key where
  matrix : Nat → Nat → Vec
  forms : Int → Nat → Vec

/-- Coefficient t of the output applied to basis monomial j in column l.
The sign is the reduction X^d = -1. -/
def entry (p : CyclotomicRingParams) (A : Key) (k i : Nat) : Int :=
  let a := A.matrix (k / p.d) (i / p.d)
  let t := k % p.d
  let j := i % p.d
  if j ≤ t then a (t - j) else -a (t + p.d - j)

def ajtaiCommit (p : CyclotomicRingParams) (A : Key) (w : Vec) : Vec :=
  fun k => ip (p.cols * p.d) (entry p A k) w % (p.q : Int)

structure RelaxedRingInstance where
  cm : Vec
  u_scalar : Int
  x_pub : Int
  r_pt : Int
  v_claim : Vec
  error : Int
  deriving Inhabited

abbrev Batch := Array RelaxedRingInstance

def row (xs : Batch) (i : Nat) := xs[i]?.getD default

def residual (x : RelaxedRingInstance) : Int :=
  x.v_claim 0 * x.v_claim 1 - x.u_scalar * x.v_claim 2 - x.error

def evalClaim (x : RelaxedRingInstance) (k : Nat) : Int :=
  if k = 3 then x.x_pub else x.v_claim k

def Opens (p : CyclotomicRingParams) (A : Key) (x : RelaxedRingInstance) (w : Vec) : Prop :=
  (∀ k, k < p.rows * p.d → ajtaiCommit p A w k = x.cm k % (p.q : Int)) ∧
  (∀ k, k < 4 → ip (p.cols * p.d) (A.forms x.r_pt k) w % (p.q : Int) =
    evalClaim x k % (p.q : Int))

def Valid (p : CyclotomicRingParams) (A : Key) (r b : Int)
    (x : RelaxedRingInstance) (w : Vec) : Prop :=
  x.r_pt = r ∧ Opens p A x w ∧ sq (p.cols * p.d) w ≤ b * b ∧ residual x % (p.q : Int) = 0

/-- Compute the public input and relaxed error to supply to `RingKey::instance`
from the same witness as the commitment and the three row evaluations. -/
def honestRow (p : CyclotomicRingParams) (A : Key) (r u : Int) (w : Vec) :
    RelaxedRingInstance :=
  let v := fun k => ip (p.cols * p.d) (A.forms r k) w % (p.q : Int)
  ⟨ajtaiCommit p A w, u, v 3, r, v, (v 0 * v 1 - u * v 2) % (p.q : Int)⟩

theorem honest_row_valid (p : CyclotomicRingParams) (A : Key) (r u : Int) (w : Vec)
    (hw : sq (p.cols * p.d) w ≤ p.B * p.B) :
    Valid p A r p.B (honestRow p A r u w) w := by
  refine ⟨rfl, ⟨?_, ?_⟩, hw, ?_⟩
  · intro k _
    exact (Int.emod_emod _ _).symm
  · intro k _
    by_cases hk : k = 3 <;> simp [evalClaim, honestRow, hk]
  · exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _).symm

def honestBatch (p : CyclotomicRingParams) (A : Key) (r : Int) (m : Nat)
    (u : Vec) (w : Nat → Vec) : Batch :=
  Array.ofFn fun i : Fin m => honestRow p A r (u i) (w i)

def mix (m : Nat) (α f : Vec) : Int := sumR m (fun i => α i * f i)

def combine (m : Nat) (α : Vec) (w : Nat → Vec) : Vec :=
  vsum m (fun i j => α i * w i j)

/-- Recompute the relaxed error from the combined evaluations, including
all cross terms. A linear combination of the old errors would be incorrect.
We keep integer representatives until a congruence is checked. -/
def foldHighArity (instances : Array RelaxedRingInstance) (r : Int) (α : Vec) :
    RelaxedRingInstance :=
  let lin := fun f : RelaxedRingInstance → Int => mix instances.size α (fun i => f (row instances i))
  let v := fun k => lin (fun x => x.v_claim k)
  let u := lin (·.u_scalar)
  ⟨fun k => lin (fun x => x.cm k), u, lin (·.x_pub), r, v, v 0 * v 1 - u * v 2⟩

private theorem fold_eval (xs : Batch) (r : Int) (α : Vec) (k : Nat) :
    evalClaim (foldHighArity xs r α) k = mix xs.size α (fun i => evalClaim (row xs i) k) := by
  by_cases h : k = 3 <;> simp [evalClaim, h, foldHighArity]

private theorem ip_mix (n m : Nat) (a α : Vec) (w : Nat → Vec) :
    ip n a (combine m α w) = mix m α (fun i => ip n a (w i)) := by
  unfold ip combine vsum mix
  simp only [← sumR_mul_left]
  rw [sumR_comm n m (fun j i => a j * (α i * w i j))]
  exact sumR_congr m _ _ fun i _ =>
    sumR_congr n _ _ fun j _ => Int.mul_left_comm _ _ _

private theorem mod_mix (q : Int) (m : Nat) (α f g : Vec)
    (h : ∀ i, i < m → f i % q = g i % q) : mix m α f % q = mix m α g % q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (mix m α f + α m * f m) % q = (mix m α g + α m * g m) % q
    rw [Int.add_emod, ih (fun i hi => h i (by omega)), Int.mul_emod, h m (by omega),
        ← Int.mul_emod, ← Int.add_emod]

private theorem opens_mix (p : CyclotomicRingParams) (A : Key) (xs : Batch) (r : Int)
    (α : Vec) (w : Nat → Vec)
    (h : ∀ i, i < xs.size → (row xs i).r_pt = r ∧ Opens p A (row xs i) (w i)) :
    Opens p A (foldHighArity xs r α) (combine xs.size α w) := by
  constructor
  · intro k hk
    unfold ajtaiCommit
    rw [ip_mix]
    exact mod_mix _ _ _ _ (fun i => (row xs i).cm k) (fun i hi => (h i hi).2.1 k hk)
  · intro k hk
    rw [fold_eval, ip_mix]
    apply mod_mix
    intro i hi
    have t := (h i hi).2.2 k hk
    rw [(h i hi).1] at t
    exact t

def Small (p : CyclotomicRingParams) (m : Nat) (α : Vec) : Prop :=
  ∀ i, i < m → α i * α i ≤ p.challenge * p.challenge

private theorem sum_const (n : Nat) (c : Int) : sumR n (fun _ => c) = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumR_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem norm_mix {p : CyclotomicRingParams} {m : Nat} (hp : Allowed p m)
    (α : Vec) (w : Nat → Vec) (hc : Small p m α)
    (hw : ∀ i, i < m → sq (p.cols * p.d) (w i) ≤ p.B * p.B) :
    sq (p.cols * p.d) (combine m α w) ≤ radius p m * radius p m := by
  have t := minkowski_sum (p.cols * p.d) m (fun i j => α i * w i j)
    (fun _ => p.challenge * p.B) (fun _ _ => Int.mul_nonneg (Int.le_of_lt hp.hc) hp.hb)
  rw [sum_const] at t
  apply t
  intro i hi
  rw [sq_smul]
  have h₁ := Int.mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg (p.cols * p.d) (w i))
  have h₂ := Int.mul_le_mul_of_nonneg_left (hw i hi) (mul_self_nonneg p.challenge)
  have e : p.challenge * p.challenge * (p.B * p.B) =
      p.challenge * p.B * (p.challenge * p.B) := by
    simp only [Int.mul_assoc, Int.mul_left_comm p.challenge p.B]
  exact Int.le_trans h₁ (e ▸ h₂)

-- A cubic round is a sum of weighted products of affine functions.
structure Point where
  weight : Int
  a : Int
  b : Int
  u : Int
  c : Int
  e : Int
  deriving Inhabited

def Point.score (x : Point) : Int := x.weight * (x.a * x.b - x.u * x.c - x.e)

def blend (x y : Point) (t : Int) : Point :=
  let l := fun a b : Int => a + t * (b - a)
  ⟨l x.weight y.weight, l x.a y.a, l x.b y.b, l x.u y.u, l x.c y.c, l x.e y.e⟩

def cubic (x y : Point) : Int × Int × Int × Int :=
  let da := y.a - x.a
  let db := y.b - x.b
  let dc := y.c - x.c
  let du := y.u - x.u
  let dw := y.weight - x.weight
  let s := x.a * x.b - x.u * x.c - x.e
  let l := da * x.b + x.a * db - du * x.c - x.u * dc - (y.e - x.e)
  let q := da * db - du * dc
  (x.weight * s, dw * s + x.weight * l, dw * l + x.weight * q, dw * q)

theorem cubic_eval (x y : Point) (t : Int) :
    (blend x y t).score = let (a,b,c,d) := cubic x y; a + t * (b + t * (c + t * d)) := by
  simp only [blend, Point.score, cubic]
  grind

def points (xs : Batch) (α : Vec) : Nat → List Point
  | 0 => []
  | n+1 =>
    let x := row xs n
    points xs α n ++ [⟨α n, x.v_claim 0, x.v_claim 1, x.u_scalar, x.v_claim 2, x.error⟩]

def total : List Point → Int
  | [] => 0
  | x :: xs => x.score + total xs

private theorem total_snoc (xs : List Point) (x : Point) :
    total (xs ++ [x]) = total xs + x.score := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => simp only [List.cons_append, total, ih, Int.add_assoc]

theorem total_points (xs : Batch) (α : Vec) (n : Nat) :
    total (points xs α n) = mix n α (fun i => residual (row xs i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [points, total_snoc, ih]; rfl

def step (t : Int) : List Point → List Point
  | [] => []
  | [x] => [blend x default t]
  | x :: y :: xs => blend x y t :: step t xs

private theorem blend_one (x y : Point) : blend x y 1 = y := by
  have e : ∀ a b : Int, a + (b - a) = b := fun a b => by omega
  simp [blend, e]

/-- Summing all remaining pairs still gives a single cubic, even on an
odd-length input. Thus all four sent values and the next claim are
evaluations of the same polynomial before reduction modulo q. -/
theorem round_degree_three : ∀ xs : List Point, ∃ a b c d : Int, ∀ t : Int,
    total (step t xs) = a + t * (b + t * (c + t * d))
  | [] => by
    refine ⟨0, 0, 0, 0, ?_⟩
    intro t
    simp [step, total]
  | [x] => by
    obtain ⟨a,b,c,d,h⟩ : ∃ a b c d, cubic x default = (a,b,c,d) :=
      ⟨_, _, _, _, rfl⟩
    refine ⟨a,b,c,d, fun t => ?_⟩
    simp only [step, total, Int.add_zero, cubic_eval, h]
  | x :: y :: xs => by
    obtain ⟨a,b,c,d,h⟩ := round_degree_three xs
    obtain ⟨e,f,g,k,he⟩ : ∃ e f g k, cubic x y = (e,f,g,k) :=
      ⟨_, _, _, _, rfl⟩
    refine ⟨e+a,f+b,g+c,k+d,fun t => ?_⟩
    simp only [step, total, cubic_eval, he, h]
    grind

theorem endpoints : ∀ xs : List Point, total (step 0 xs) + total (step 1 xs) = total xs
  | [] => rfl
  | [x] => by
    have h0 : blend x default 0 = x := by simp [blend]
    have hz : Point.score default = 0 := rfl
    simp only [step, total, h0, blend_one, hz, Int.add_zero]
  | x :: y :: xs => by
    have h := endpoints xs
    have h0 : blend x y 0 = x := by simp [blend]
    simp only [step, total, h0, blend_one]
    omega

/-- Four values specify each polynomial. The verifier replays the public
table at the challenge as well, avoiding any division in the ring. -/
def message (q : Int) (xs : List Point) : Fin 4 → Int :=
  fun i => total (step i.val xs) % q

def rounds (q : Int) : List Int → List Point → List (Fin 4 → Int)
  | [], _ => []
  | t :: ts, xs => message q xs :: rounds q ts (step t xs)

def replay (q : Int) : List Int → List Point → Int → List (Fin 4 → Int) → Prop
  | [], xs, c, ms => ms = [] ∧ c = total xs % q
  | t :: ts, xs, c, ms => ∃ tail, ms = message q xs :: tail ∧
      c = (message q xs 0 + message q xs 1) % q ∧
      replay q ts (step t xs) (total (step t xs) % q) tail

theorem replay_exact (q : Int) (ts : List Int) (xs : List Point) (c : Int)
    (ms : List (Fin 4 → Int)) :
    replay q ts xs c ms ↔ ms = rounds q ts xs ∧ c = total xs % q := by
  induction ts generalizing xs c ms with
  | nil => rfl
  | cons t ts ih =>
    have e : (message q xs 0 + message q xs 1) % q = total xs % q := by
      change (total (step 0 xs) % q + total (step 1 xs) % q) % q = _
      rw [← Int.add_emod, endpoints]
    simp only [replay, ih, e, rounds, and_true]
    constructor
    · rintro ⟨tail, h, hc, ht⟩
      exact ⟨ht ▸ h, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨_, h, hc, rfl⟩


/-- A batch transcript has exactly ceil(log₂ M) rounds. The public row table
is known, so the final opening in this replay is a direct evaluation. -/
def Accept (p : CyclotomicRingParams) (A : Key) (xs : Batch) (r : Int) (α : Vec)
    (ts : List Int) (ms : List (Fin 4 → Int)) (z : Vec) : Prop :=
  Small p xs.size α ∧ ts.length = Nat.log2 (xs.size - 1) + 1 ∧
  replay p.q ts (points xs α xs.size) 0 ms ∧
  Valid p A r (radius p xs.size) (foldHighArity xs r α) z

private theorem mix_zero (m : Nat) (α : Vec) (q : Int) :
    mix m α (fun _ => 0) % q = 0 := by
  simp [mix, sumR_const_zero]

/-- Arithmetic realizability as functions of *arbitrary* private input
coefficients. Public data and challenges are fixed constants. The only
constructors are input, constant, addition and multiplication. -/
abbrev PrivateInput := Nat × Nat → Int

inductive Arithmetic : (PrivateInput → Int) → Prop where
  | variableAt (i : Nat × Nat) : Arithmetic (fun w => w i)
  | literal (a : Int) : Arithmetic (fun _ => a)
  | plus {f g} : Arithmetic f → Arithmetic g → Arithmetic (fun w => f w + g w)
  | times {f g} : Arithmetic f → Arithmetic g → Arithmetic (fun w => f w * g w)

private theorem arith_sum (m : Nat) (f : PrivateInput → Nat → Int)
    (hf : ∀ i, Arithmetic (fun w => f w i)) :
    Arithmetic (fun w => sumR m (f w)) := by
  induction m with
  | zero => exact .literal 0
  | succ m ih => exact .plus ih (hf m)

/-- Private work of the fold, up to the public modular comparisons and
integer bound. The sumcheck replays on public values alone. No oracle
appears in the arithmetic realization of z, A z, the four forms or ‖z‖². -/
def HashFree (p : CyclotomicRingParams) (A : Key) (m : Nat) (r : Int) (α : Vec) : Prop :=
  let z := fun w : PrivateInput => combine m α (fun i j => w (i,j))
  (∀ j, Arithmetic (fun w => z w j)) ∧
  (∀ k, Arithmetic (fun w => ip (p.cols * p.d) (entry p A k) (z w))) ∧
  (∀ k, Arithmetic (fun w => ip (p.cols * p.d) (A.forms r k) (z w))) ∧
  Arithmetic (fun w => sq (p.cols * p.d) (z w))

theorem no_recursive_hashes (p : CyclotomicRingParams) (A : Key) (m : Nat) (r : Int) (α : Vec) :
    HashFree p A m r α := by
  let z := fun w : PrivateInput => combine m α (fun i j => w (i,j))
  have hz : ∀ j, Arithmetic (fun w => z w j) := fun j =>
    arith_sum m (fun w i => α i * w (i,j))
      (fun i => .times (.literal (α i)) (.variableAt (i,j)))
  have hl : ∀ f : Vec, Arithmetic (fun w => ip (p.cols * p.d) f (z w)) := fun f =>
    arith_sum _ (fun w j => f j * z w j) (fun j => .times (.literal (f j)) (hz j))
  exact ⟨hz, fun k => hl (entry p A k), fun k => hl (A.forms r k),
    arith_sum _ (fun w j => z w j * z w j) (fun j => .times (hz j) (hz j))⟩

/-- The private DRGPOOL5 representation has 3450 bytes encoded as
6900 nibbles, a leading 1 and zero padding to 27 elements of degree 256. -/
def pool5Params : CyclotomicRingParams := ⟨256, Q1, 8192, 127, 27, 3⟩

theorem pool5_allowed (m : Nat) (hm : 64 ≤ m) (hmax : m ≤ 1024) : Allowed pool5Params m := by
  have h0 : 0 ≤ radius pool5Params m := by
    change 0 ≤ (m : Int) * (127 * 8192)
    exact Int.mul_nonneg (Int.natCast_nonneg _) (by decide)
  have h1 : radius pool5Params m ≤ 1065353216 := by
    change (m : Int) * (127 * 8192) ≤ _
    omega
  refine ⟨Or.inr rfl, rfl, by decide, ⟨by omega, hmax⟩, by decide, by decide, ?_, ?_⟩
  · have h2 := Int.mul_le_mul_of_nonneg_right h1 h0
    have h3 := Int.mul_le_mul_of_nonneg_left h1 (show (0:Int) ≤ 1065353216 by decide)
    exact Int.lt_of_le_of_lt (Int.le_trans h2 h3) (by decide)
  · change radius pool5Params m + radius pool5Params m < 2305843009213554689
    omega

theorem high_arity_fold_completeness {p : CyclotomicRingParams} {xs : Batch}
    (hp : Allowed p xs.size) (A : Key) (r : Int) (w : Nat → Vec) (α : Vec)
    (hc : Small p xs.size α) (ts : List Int) (ht : ts.length = Nat.log2 (xs.size - 1) + 1)
    (h : ∀ i, i < xs.size → Valid p A r p.B (row xs i) (w i)) :
    Accept p A xs r α ts (rounds p.q ts (points xs α xs.size)) (combine xs.size α w) ∧
    sq (p.cols * p.d) (combine xs.size α w) < (p.q : Int) / 2 ∧ HashFree p A xs.size r α := by
  have hn := norm_mix hp α w hc (fun i hi => (h i hi).2.2.1)
  refine ⟨⟨hc, ht, ?_, rfl, ?_, hn, ?_⟩, Int.lt_of_le_of_lt hn hp.nowrap,
    no_recursive_hashes ..⟩
  · apply (replay_exact ..).mpr
    refine ⟨rfl, ?_⟩
    rw [total_points]
    exact ((mod_mix p.q xs.size α _ (fun _ => 0)
      (fun i hi => (h i hi).2.2.2.trans (Int.zero_emod _).symm)).trans
        (mix_zero _ _ _)).symm
  · exact opens_mix p A xs r α w fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩
  · simp [residual, foldHighArity]

/-- For the honest private combination, the verifier accepts exactly the
computed public rounds. Only the witnesses and external coins need bounds. -/
theorem honest_batch_accept_iff {p : CyclotomicRingParams} {m : Nat} (hp : Allowed p m)
    (A : Key) (r : Int) (u : Vec) (w : Nat → Vec)
    (hw : ∀ i, i < m → sq (p.cols * p.d) (w i) ≤ p.B * p.B)
    (α : Vec) (hc : Small p m α) (ts : List Int) (ht : ts.length = Nat.log2 (m - 1) + 1)
    {ms : List (Fin 4 → Int)} :
    let xs := honestBatch p A r m u w
    Accept p A xs r α ts ms (combine m α w) ↔ ms = rounds p.q ts (points xs α m) := by
  intro xs
  have sz : xs.size = m := Array.size_ofFn
  constructor
  · intro h
    simpa only [sz] using ((replay_exact ..).mp h.2.2.1).1
  rintro rfl
  have valid : ∀ i, i < xs.size → Valid p A r p.B (row xs i) (w i) := by
    intro i hi
    rw [row, Array.getElem?_eq_getElem hi, Option.getD_some]
    simp only [xs, honestBatch, Array.getElem_ofFn]
    exact honest_row_valid p A r (u i) (w i) (hw i (sz ▸ hi))
  simpa only [sz] using (high_arity_fold_completeness (xs := xs) (p := p)
    (sz.symm ▸ hp) A r w α (sz.symm ▸ hc) ts (sz.symm ▸ ht) valid).1

/-- Coordinate forks have integral inverse differences. No matrix inversion
over the quotient ring or division by a challenge is required. -/
def bump (α : Vec) (j : Nat) : Vec := fun i => if i = j then α i + 1 else α i

theorem mix_bump (α f : Vec) (m j : Nat) (hj : j < m) :
    mix m (bump α j) f = mix m α f + f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    change mix m (bump α j) f + bump α j m * f m = mix m α f + α m * f m + f j
    by_cases he : m = j
    · subst j
      have h0 : mix m (bump α m) f = mix m α f := by
        apply sumR_congr
        intro i hi
        simp [bump, Nat.ne_of_lt hi]
      rw [h0]
      simp [bump, Int.add_mul, Int.add_assoc]
    · rw [ih (by omega)]
      simp only [bump, he, ↓reduceIte]
      omega

def diff (a b : Vec) : Vec := fun j => a j - b j

private theorem ip_diff (n : Nat) (a x y : Vec) :
    ip n a (diff x y) = ip n a x - ip n a y := by
  simp only [ip, diff, Int.mul_sub, PikkuFoldSound.sumR_sub']

private theorem undo (q x y : Int) (α f : Vec) (m i : Nat) (hi : i < m)
    (hx : x % q = mix m (bump α i) f % q) (hy : y % q = mix m α f % q) :
    (x - y) % q = f i % q := by
  rw [Int.sub_emod, hx, hy, ← Int.sub_emod, mix_bump α f m i hi,
    show mix m α f + f i - mix m α f = f i by omega]

theorem opens_difference {p : CyclotomicRingParams} {A : Key} {xs : Batch} {r : Int}
    {α z z' : Vec} {i : Nat} (hi : i < xs.size) (hr : (row xs i).r_pt = r)
    (h : Opens p A (foldHighArity xs r α) z)
    (h' : Opens p A (foldHighArity xs r (bump α i)) z') :
    Opens p A (row xs i) (diff z' z) := by
  constructor
  · intro k hk
    unfold ajtaiCommit
    rw [ip_diff]
    exact undo _ _ _ α (fun j => (row xs j).cm k) _ _ hi (h'.1 k hk) (h.1 k hk)
  · intro k hk
    have t := h.2 k hk
    have t' := h'.2 k hk
    rw [fold_eval] at t t'
    rw [hr, ip_diff]
    exact undo _ _ _ α (fun j => evalClaim (row xs j) k) _ _ hi t' t

private theorem residual_mix {p : CyclotomicRingParams} {A : Key} {xs : Batch}
    {r : Int} {α z : Vec} {ts : List Int} {ms : List (Fin 4 → Int)}
    (h : Accept p A xs r α ts ms z) :
    mix xs.size α (fun i => residual (row xs i)) % (p.q : Int) = 0 := by
  rw [← total_points]
  exact ((replay_exact ..).mp h.2.2.1).2.symm

/-- Exact integer projection, computable from two private openings. Checking
only their separate radii would give 2R instead of B. -/
def projection (n : Nat) (a b : Vec) : Int := sq n a + sq n b - 2 * ip n a b

theorem projection_exact (n : Nat) (a b : Vec) : sq n (diff a b) = projection n a b := by
  have h : ip n a (fun j => -b j) = -ip n a b := by
    simp only [ip, Int.mul_neg, sumR_neg]
  have e : diff a b = fun j => a j + -b j := by funext j; exact Int.sub_eq_add_neg
  rw [e, sq_add, sq_neg, h, Int.mul_neg, projection, Int.sub_eq_add_neg]

theorem honest_projection (n m i : Nat) (hi : i < m) (α : Vec) (w : Nat → Vec) :
    projection n (combine m (bump α i) w) (combine m α w) = sq n (w i) := by
  rw [← projection_exact]
  have e : diff (combine m (bump α i) w) (combine m α w) = w i := by
    funext j
    change mix m (bump α i) (fun t => w t j) - mix m α (fun t => w t j) = w i j
    rw [mix_bump _ _ _ _ hi]
    omega
  rw [e]

/-- Every anchor in the interior of the challenge box admits the complete
honest fork family. This includes each possible output of the host sampler
with bound 127. It makes no assumption on the sumcheck evaluation coins. -/
theorem honest_coordinate_forks {p : CyclotomicRingParams} {xs : Batch}
    (hp : Allowed p xs.size) (A : Key) (r : Int) (w : Nat → Vec) (α : Vec)
    (hc : ∀ i, i < xs.size → -p.challenge < α i ∧ α i < p.challenge)
    (ts : List Int) (us : Nat → List Int) (ht : ts.length = Nat.log2 (xs.size - 1) + 1)
    (hu : ∀ i, i < xs.size → (us i).length = ts.length)
    (h : ∀ i, i < xs.size → Valid p A r p.B (row xs i) (w i)) :
    let z := combine xs.size α w
    Accept p A xs r α ts (rounds p.q ts (points xs α xs.size)) z ∧
    ∀ i, i < xs.size →
      Accept p A xs r (bump α i) (us i)
        (rounds p.q (us i) (points xs (bump α i) xs.size)) (combine xs.size (bump α i) w) ∧
      projection (p.cols * p.d) (combine xs.size (bump α i) w) z ≤ p.B * p.B := by
  have box : ∀ x : Int, -p.challenge ≤ x → x ≤ p.challenge →
      x * x ≤ p.challenge * p.challenge := by
    intro x lo hi
    have hn := Int.mul_nonneg (show 0 ≤ p.challenge - x by omega)
      (show 0 ≤ p.challenge + x by omega)
    grind
  have small : Small p xs.size α := fun i hi =>
    box _ (Int.le_of_lt (hc i hi).1) (Int.le_of_lt (hc i hi).2)
  refine ⟨(high_arity_fold_completeness hp A r w α small ts ht h).1, ?_⟩
  intro i hi
  have fork : Small p xs.size (bump α i) := by
    intro j hj
    have bounds := hc j hj
    apply box <;> unfold bump <;> split <;> omega
  refine ⟨(high_arity_fold_completeness hp A r w _ fork (us i) ((hu i hi).trans ht) h).1, ?_⟩
  rw [honest_projection _ _ _ hi]
  exact (h i hi).2.2.1

/-- A kernel vector must be nonzero even in the quotient. -/
def ModuleSisCollision (p : CyclotomicRingParams) (A : Key) (bound : Int) (z : Vec) : Prop :=
  (∃ j, j < p.cols * p.d ∧ ¬ (p.q : Int) ∣ z j) ∧
  (∀ k, k < p.rows * p.d → ajtaiCommit p A z k = 0) ∧
  sq (p.cols * p.d) z ≤ bound * bound

private theorem radius_nonneg {p : CyclotomicRingParams} {m : Nat} (hp : Allowed p m) :
    0 ≤ radius p m :=
  Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.le_of_lt hp.hc) hp.hb)

theorem diff_bound (n : Nat) (b : Int) (hb : 0 ≤ b) (x y : Vec)
    (hx : sq n x ≤ b * b) (hy : sq n y ≤ b * b) :
    sq n (diff x y) ≤ (b + b) * (b + b) := by
  have e : diff x y = fun i => x i + -y i := by funext i; exact Int.sub_eq_add_neg
  rw [e]
  exact minkowski n b b x (fun i => -y i) hb hb hx (by rw [sq_neg]; exact hy)

/-- What two accepting transcripts alone give, even without the
shortening check. This larger radius is not the client's B. -/
theorem unprojected_difference {p : CyclotomicRingParams} {A : Key} {xs : Batch}
    {r : Int} {i : Nat} (hp : Allowed p xs.size) (hi : i < xs.size)
    (hr : (row xs i).r_pt = r) {α z z' : Vec} {ts ts' : List Int}
    {ms ms' : List (Fin 4 → Int)}
    (anchor : Accept p A xs r α ts ms z)
    (fork : Accept p A xs r (bump α i) ts' ms' z') :
    Valid p A r (radius p xs.size + radius p xs.size) (row xs i) (diff z' z) := by
  refine ⟨hr, opens_difference hi hr anchor.2.2.2.2.1 fork.2.2.2.2.1,
    diff_bound _ _ (radius_nonneg hp) _ _ fork.2.2.2.2.2.1 anchor.2.2.2.2.2.1, ?_⟩
  have hh := undo (p.q : Int) 0 0 α (fun j => residual (row xs j)) _ _ hi
    ((Int.zero_emod _).trans (residual_mix fork).symm)
    ((Int.zero_emod _).trans (residual_mix anchor).symm)
  simpa using hh.symm

/-- The M+1 challenges must open the same array. All fork messages and
sumcheck evaluation points can differ. The left outcome also certifies
consistency of the extracted witnesses with the anchor as integers. -/
theorem high_arity_fold_knowledge_soundness_or_msis
    {p : CyclotomicRingParams} (A : Key) (xs : Batch) (hp : Allowed p xs.size)
    (r : Int) (hr : ∀ i, i < xs.size → (row xs i).r_pt = r)
    (α z : Vec) (zs : Nat → Vec) (ts : List Int) (ms : List (Fin 4 → Int))
    (us : Nat → List Int) (fs : Nat → List (Fin 4 → Int))
    (anchor : Accept p A xs r α ts ms z)
    (forks : ∀ i, i < xs.size → Accept p A xs r (bump α i) (us i) (fs i) (zs i) ∧
      projection (p.cols * p.d) (zs i) z ≤ p.B * p.B) :
    let w := fun i => diff (zs i) z
    let b := radius p xs.size
    ((∀ i, i < xs.size → Valid p A r p.B (row xs i) (w i)) ∧
      (∀ j, j < p.cols * p.d → z j = combine xs.size α w j)) ∨
    ModuleSisCollision p A (b + b) (diff z (combine xs.size α w)) := by
  let w := fun i => diff (zs i) z
  have valid : ∀ i, i < xs.size → Valid p A r p.B (row xs i) (w i) := by
    intro i hi
    obtain ⟨fork, hn⟩ := forks i hi
    have v := unprojected_difference hp hi (hr i hi) anchor fork
    rw [← projection_exact] at hn
    exact ⟨v.1, v.2.1, hn, v.2.2.2⟩
  let y := combine xs.size α w
  by_cases h : ∀ j, j < p.cols * p.d → z j = y j
  · exact Or.inl ⟨valid, h⟩
  right
  have hy := norm_mix hp α w anchor.1 (fun i hi => (valid i hi).2.2.1)
  have hz := anchor.2.2.2.2.2.1
  have hd := diff_bound _ _ (radius_nonneg hp) z y hz hy
  refine ⟨?_, ?_, hd⟩
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp h
    have hj' : j < p.cols * p.d := by
      by_cases t : j < p.cols * p.d
      · exact t
      · exact False.elim (hj (fun u => False.elim (t u)))
    have ne : z j - y j ≠ 0 := by
      intro he
      apply hj
      intro _
      omega
    exact ⟨j, hj', PikkuFoldSound.coeff_not_dvd _ _ _ _
      (Int.add_nonneg (radius_nonneg hp) (radius_nonneg hp)) hp.sis hd j hj' ne⟩
  · intro k hk
    have ho := opens_mix p A xs r α w (fun i hi => ⟨hr i hi, (valid i hi).2.1⟩)
    unfold ajtaiCommit
    rw [ip_diff]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      ((anchor.2.2.2.2.1.1 k hk).trans (ho.1 k hk).symm)

-- Same values as the Rust schoolbook/NTT and cubic KATs.
private def katParams : CyclotomicRingParams := ⟨64, Q1, 32, 8, 1, 1⟩
private def katKey : Key :=
  ⟨fun _ _ i => if i = 0 then 2 else if i = 63 then 3 else 0, fun _ _ _ => 0⟩
private def katW : Vec := fun i => if i = 0 then 5 else if i = 1 then 7 else 0

set_option maxRecDepth 4096 in
theorem commitment_kat :
    let cm := ajtaiCommit katParams katKey katW
    (cm 0, cm 1, cm 63) = (2305843009213554678, 14, 15) := by decide +kernel

theorem cubic_kat :
    let xs : List Point := [⟨2,3,5,1,15,0⟩, ⟨7,11,13,2,70,3⟩]
    (message Q1 xs 0, message Q1 xs 1, message Q1 xs 2, message Q1 xs 3,
      total (step 4 xs) % (Q1 : Int)) = (0,0,216,918,2376) := by decide +kernel

/-- At the host minimum arity, use 64 distinct nonzero witnesses and
coefficients. The six rounds and the computed opening work for any key. -/
theorem pool5_honest_64 (A : Key) (r : Int) :
    let w := fun (i _ : Nat) => 64 - (i : Int)
    let α := fun i : Nat => (i : Int) + 1
    let ts : List Int := [2, 3, 4, 5, 6, 7]
    let xs := honestBatch pool5Params A r 64 (fun _ => 1) w
    let z := combine 64 α w
    xs.size = 64 ∧ Accept pool5Params A xs r α ts (rounds Q1 ts (points xs α 64)) z ∧
      ∀ j, z j = 45760 := by
  refine ⟨Array.size_ofFn, (honest_batch_accept_iff (pool5_allowed 64 (by decide) (by decide))
    A r _ _ ?_ _ ?_ _ (by decide)).mpr rfl, ?_⟩
  · intro i hi
    rw [sq, sum_const]
    have h : 64 - (i : Int) ≤ 64 := by omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul h h (by omega) (by decide)) (Int.natCast_nonneg _)) (by decide)
  · intro i hi
    change ((i : Int) + 1) * (i + 1) ≤ 127 * 127
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by decide)
  · intro j
    change sumR 64 (fun i => ((i : Int) + 1) * (64 - i)) = 45760
    decide +kernel

/-- Construct both points of `cubic_kat` from short openings. The third
form scales coefficient two by five. The fourth reads the public input. -/
theorem honest_fold_kat :
    let A : Key := { katKey with forms := fun _ k j =>
      if j = k then (if k = 2 then 5 else 1) else 0 }
    let w : Nat → Vec := fun i j =>
      if i = 0 then [3, 5, 3, 1][j]?.getD 0 else [11, 13, 14, 2][j]?.getD 0
    let α : Vec := fun i => if i = 0 then 2 else 7
    let xs := honestBatch katParams A 11 2 (fun i => i + 1) w
    let ps := points xs α 2
    let y := foldHighArity xs 11 α
    Accept katParams A xs 11 α [4] (rounds Q1 [4] ps) (combine 2 α w) ∧
      (message Q1 ps 0, message Q1 ps 1, message Q1 ps 2, message Q1 ps 3,
        total (step 4 ps) % (Q1 : Int)) = (0,0,216,918,2376) ∧
      (y.x_pub, y.error, y.cm 0 % (Q1 : Int)) = (16, 63, 2305843009213554552) := by
  have hp : Allowed katParams 2 :=
    ⟨Or.inl rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨(honest_batch_accept_iff hp _ _ _ _ ?_ _ ?_ _ (by decide)).mpr rfl, ?_⟩
  · intro i _
    by_cases h : i = 0 <;> simp only [h, ↓reduceIte] <;> decide +kernel
  · intro i _
    by_cases h : i = 0 <;> simp only [h, ↓reduceIte] <;> decide
  · decide +kernel

/- Removing the integer norm test makes a full-modulus lift
indistinguishable from zero to the commitment congruence. -/
set_option maxRecDepth 4096 in
#tooth wraparound_without_l2 :
    let w := fun i : Nat => if i = 0 then (Q1 : Int) else 0
    ajtaiCommit katParams katKey w = ajtaiCommit katParams katKey (fun _ => 0) ∧
    (Q1 : Int) * Q1 ≤ sq 64 w ∧ ¬ sq 64 w ≤ katParams.B * katParams.B := by
  dsimp only
  constructor
  · funext k
    unfold ajtaiCommit ip
    apply mod_mix (Q1 : Int) 64 (entry katParams katKey k)
      (fun i => if i = 0 then (Q1 : Int) else 0) (fun _ => 0)
    intro i _
    split <;> simp
  · decide +kernel

#tooth equal_challenges_lose_a_row :
    mix 2 (fun _ => 1) (fun i => if i = 0 then 1 else -1) = 0 ∧
    mix 2 (bump (fun _ => 1) 0) (fun i => if i = 0 then 1 else -1) = 1 := by decide

#tooth individual_radii_do_not_shorten :
    let z := fun _ : Nat => (0 : Int)
    let y := fun _ : Nat => (8193 : Int)
    let b := radius pool5Params 64
    sq 1 z ≤ b * b ∧ sq 1 y ≤ b * b ∧
    ¬ projection 1 y z ≤ pool5Params.B * pool5Params.B := by decide +kernel

#assert_std_axioms high_arity_fold_completeness high_arity_fold_knowledge_soundness_or_msis
  honest_row_valid honest_batch_accept_iff pool5_honest_64 honest_fold_kat
  honest_coordinate_forks individual_radii_do_not_shorten
  pool5_allowed no_recursive_hashes unprojected_difference
  cubic_eval round_degree_three replay_exact honest_projection norm_mix commitment_kat cubic_kat
  wraparound_without_l2 equal_challenges_lose_a_row

end Dsig.Crypto.HighArityRingFold
