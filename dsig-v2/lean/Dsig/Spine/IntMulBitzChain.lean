import Dsig.Spine.IntMulBitzChainLevels
import Dsig.Spine.IntMulBitzLift
import Dsig.BinField.ChallengeField

/-!
# `Dsig.Spine.IntMulBitzChain` — the v4 multiplier (multi-level BitZ) as one counted reduction

A protocol model: the multiplier's BitZ front with committed partial sums (design
`~/.dww-xbus/mulfam/design-v4.md`), on the row groups of a `Plan` over the committed segment `seg`,
the level plan `LP` (`LevelPlan`), challenges drawn in a ring `C` (`GF(2^320)` or `GF(2^192)`) and
read in `F_q` through `φ`, a generator `g ∈ C` of order `2^bits - 1`. `dsig_slab::intmul::IntMulCo`
runs protocol v3; of this one there is no Rust prover and no compiled receiver yet, only the
measurement prototypes `dsig-slab/src/intmul/bitz_proto.rs` and `forest.rs`. `Plan.chainV4` is the
reduction (a `Red`: the checks a receiver of the protocol runs, called the receiver below), in
protocol order:

1. – 5. the front over `F_q` (`Dsig.Spine.IntMulBitzChainFront`): `τ`, `|τ| = n`, the mapped stage
   of the groups' families, the sent run values, `λ`;
6. the prover's second message (tag `3`, decoded by `decAux`): every nonterminal level's committed
   expansion bits and the terminal sums `T_j`; the receiver checks `T_j < 2^bits` and
   `Σ_j c_j T_j = u (mod q)` (`auxCheck`, `Dsig.Spine.IntMulBitzChainLevels`);
7. `κ` over the `nC = n - r0` column variables: the root differences of every level (left forest
   minus right forest; terminal: left forest minus `g^(T_j)`), claimed zero on every column
   (`zeroRed` of `Dsig.Spine.IntMulSound`, one flip a coordinate), then the sent roots at `κ`
   (tag `4`), one per nonterminal level, as the claims of both of its forests (`rootStep`);
8. the `2 |es| + 1` forests as one batched tree GKR over the columns (`Trees`: tree `2 l` the left
   forest of level `l`, leaves `sel(x_(y,j), g^(a_y))`; tree `2 l + 1` the right forest, leaves
   `sel(x'_(h,j), g^(2^h))`; `batchTreeRedA` with gates of arity `2^a`, every forest's depth
   rounded up to a multiple of `a` with leaves `1`; tags `5`, `6`), the trees chosen by the state
   (`Red.param`: their leaves depend on `ρ`, `λ` and the second message).

**Input and output claims.** The input claim (`Plan.frontIn`) is that every group's residual
vanishes on every row. The output claim (`Plan.chainOut`) is: the lengths of `τ` and `ρ`, every
parity claim (`parityOK`: `Σ_y (a_y mod 2) x_(y,j) = x'_(0,j)` mod 2 per level and column,
terminal: `= T_j` mod 2), and every forest's leaf claim (`chainOut_iff`: the leaf table's
extension at its point), all of them claims on the bit tables (the operand words read in place
and the second message's table) for the linear stage.

**What the output claim leaves open.** It is not reduced further here: it holds one parity
equation for every column of every level and one leaf claim for every forest, each a statement
about the bit tables as functions. Reducing the parity equations to one point, the leaf claims to
evaluation claims the commitment opens, and committing the second message (here a message in the
clear; `Dsig.Spine.JointOpening`) are not in this module, so the count below bounds acceptance
with claims that no receiver checks yet.

* `chainV4_sound`: round by round from the input claim to the output claim.
* `chainV4_degSum`: the flips sum to `errorNumeratorV4 F n b M nC T a k =
  F (n + b + 3 n + M - 1) + nC + batchNumA T a nC k`, `k = DT / a` layers of arity `2^a`;
  `chainV4_sched`: the receiver's degree schedule is `chainV4Sched P LP a F`, entry by entry.
* `chainV4_count`, `chainV4_count'`: **for every prover strategy, if some row of some group is not
  exact, the challenge tuples from a duplicate-free `S` on which the receiver accepts with true
  output claims number at most `errorNumeratorV4 · |S|^(N - 1)`.**
* `chainV4_count_bin320`, `chainV4_count_bin192`: the same at `GF(2^320)` and `GF(2^192)` with
  `φ = phiQ` (`F = 2^145`, `fib_phiQ320`; `F = 2^17`, `fib_phiQ192`) and the field's generator.
-/

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Spine.IntMulBitzChain
open Dsig.Spine.PrimeField
open Dsig.Spine.IntMulBitz (q wsum)
open Dsig.Spine.IntMulBitzLevels (Level colSum)
open Dsig.Spine.IntMulExponent (HasOrder leafProd sel)
open Dsig.Compiler.SlabSum (order prodsVal linsVal)
open Dsig.BinField (npow)

set_option autoImplicit false

namespace Dsig.Spine.IntMulBitzChain

/-- **The error numerator of protocol v4**: the front over `F_q` (`F` drawn values a residue;
`n` zero-check rounds, `b` stage coins, `3 n` for the stage's cubic rounds, `M - 1` for `λ` over
`M` runs) and the binary part (`nC` root-difference coordinates and the batched tree GKR over
`T` forests and `nC` column variables, `k` layers of gates of arity `2^a`). The linear stage's own
error is added where the output claims are fed to it. -/
def errorNumeratorV4 (F n b M nC T a k : Nat) : Nat :=
  F * (n + b + 3 * n + (M - 1)) + nC + batchNumA T a nC k

/-- `x` rounded up to a multiple of `a`. -/
def roundUp (a x : Nat) : Nat := a * ((x + a - 1) / a)

theorem le_roundUp {a : Nat} (ha : 0 < a) (x : Nat) : x ≤ roundUp a x := by
  have hd := Nat.div_add_mod (x + a - 1) a
  have hm := Nat.mod_lt (x + a - 1) ha
  unfold roundUp
  omega

theorem dvd_roundUp (a x : Nat) : a ∣ roundUp a x := Nat.dvd_mul_right _ _

end Dsig.Spine.IntMulBitzChain

namespace Dsig.Spine.IntMulSound

/-! ## Trees that differ only in their leaves run the same receiver -/

section SameShape

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem batchTreeRedA_shape (F : Trees R) (L : Nat → Nat → R) (a tagR tagC : Nat) :
    ∀ k l, (batchTreeRedA { F with L := L } a tagR tagC l k).N = (batchTreeRedA F a tagR tagC l k).N
      ∧ (batchTreeRedA { F with L := L } a tagR tagC l k).deg = (batchTreeRedA F a tagR tagC l k).deg
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, l => by
    obtain ⟨hN, hd⟩ := batchTreeRedA_shape F L a tagR tagC k (l + a)
    refine ⟨?_, ?_⟩
    · show (Trees.layerA { F with L := L } a tagR tagC l).N + (batchTreeRedA { F with L := L } a tagR tagC (l + a) k).N
        = (Trees.layerA F a tagR tagC l).N + (batchTreeRedA F a tagR tagC (l + a) k).N
      rw [hN]; rfl
    · show (fun i => if i < (Trees.layerA { F with L := L } a tagR tagC l).N then (Trees.layerA { F with L := L } a tagR tagC l).deg i
          else (batchTreeRedA { F with L := L } a tagR tagC (l + a) k).deg (i - (Trees.layerA { F with L := L } a tagR tagC l).N))
        = (fun i => if i < (Trees.layerA F a tagR tagC l).N then (Trees.layerA F a tagR tagC l).deg i
          else (batchTreeRedA F a tagR tagC (l + a) k).deg (i - (Trees.layerA F a tagR tagC l).N))
      rw [hd]; rfl

end SameShape

/-! ## Degree schedules -/

section Schedule

variable {R : Type}

/-- `L` is the degree schedule of `ρ`: one entry per challenge, entry `i` the bound `ρ.deg i`. -/
def Red.Sched {A B : Type} (ρ : Red R A B) (L : List Nat) : Prop :=
  L.length = ρ.N ∧ ∀ i, i < ρ.N → ρ.deg i = L.getD i 0

theorem getD_append_nat : ∀ (l l' : List Nat) (i : Nat),
    (l ++ l').getD i 0 = if i < l.length then l.getD i 0 else l'.getD (i - l.length) 0
  | [], l', i => by simp
  | x :: l, l', 0 => by simp
  | x :: l, l', i + 1 => by
    simp only [List.cons_append, List.getD_cons_succ, List.length_cons, getD_append_nat l l' i,
      Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem Red.Sched.comp {A B C' : Type} {ρ₁ : Red R A B} {ρ₂ : Red R B C'} {L₁ L₂ : List Nat}
    (h₁ : ρ₁.Sched L₁) (h₂ : ρ₂.Sched L₂) : (ρ₁.comp ρ₂).Sched (L₁ ++ L₂) := by
  refine ⟨by rw [List.length_append, h₁.1, h₂.1]; rfl, fun i hi => ?_⟩
  rw [getD_append_nat, h₁.1]
  show (if i < ρ₁.N then ρ₁.deg i else ρ₂.deg (i - ρ₁.N)) = _
  split
  · next h => exact h₁.2 i h
  · next h => exact h₂.2 _ (by simp only [Red.comp_N] at hi; omega)

theorem Red.Sched.step {A B : Type} (k : Nat) (f : A → List R → Option B) (inA : A → Bool) :
    (Red.step k f inA).Sched [] := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Red.Sched.const {A B : Type} (ρ : Red R A B) (n c : Nat) (hN : ρ.N = n)
    (hd : ∀ i, i < n → ρ.deg i = c) : ρ.Sched (List.replicate n c) := by
  refine ⟨by rw [List.length_replicate, hN], fun i hi => ?_⟩
  rw [hN] at hi
  rw [hd i hi, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]
  rfl

theorem Red.Sched.eq {A B : Type} {ρ : Red R A B} {L L' : List Nat} (h : ρ.Sched L) (e : L = L') :
    ρ.Sched L' := e ▸ h

theorem Red.Sched.param {X A B : Type} {ρ₀ : Red R A B} {L : List Nat} (h : ρ₀.Sched L) (ok : X → Bool)
    (ρ : X → Red R A B) : (Red.param ρ₀.N ρ₀.deg ok ρ).Sched L := h

/-- The batched tree GKR's schedule from a level of `d` variables, `k` layers of arity `2^a`:
per layer `T - 1` (`β`), `d` rounds of degree `2^a + 1`, `a` line challenges of degree `1`. -/
def treeSched (T a : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | d, k + 1 => ((T - 1) :: List.replicate d (2 ^ a + 1) ++ List.replicate a 1) ++ treeSched T a (d + a) k

variable [LawfulIntegralDomain R] [DecidableEq R]

theorem Trees.layerA_sched (F : Trees R) (a tagR tagC l : Nat) :
    (F.layerA a tagR tagC l).Sched ((F.T - 1) :: List.replicate (F.n + l) (2 ^ a + 1) ++ List.replicate a 1) := by
  have hs : ∀ {A B : Type} (k : Nat) (f : A → List R → Option B) (inA : A → Bool),
      (Red.step (R := R) k f inA).Sched [] := fun _ _ _ => Red.Sched.step _ _ _
  refine Red.Sched.eq (((((Red.Sched.const _ 1 (F.T - 1) rfl fun _ _ => rfl).comp (hs _ _ _)).comp
    (Red.Sched.const _ (F.n + l) (2 ^ a + 1) rfl fun _ _ => rfl)).comp (hs _ _ _)).comp
    ((Red.Sched.const _ a 1 rfl fun _ _ => rfl).comp (hs _ _ _))) ?_
  simp only [List.append_nil, List.nil_append, List.replicate_one, List.cons_append]

theorem batchTreeRedA_sched (F : Trees R) (a tagR tagC : Nat) :
    ∀ k l, (batchTreeRedA F a tagR tagC l k).Sched (treeSched F.T a (F.n + l) k)
  | 0, _ => Red.Sched.step _ _ _
  | k + 1, l => by
    have h := (F.layerA_sched a tagR tagC l).comp (batchTreeRedA_sched F a tagR tagC k (l + a))
    rw [show F.n + (l + a) = F.n + l + a by omega] at h
    exact h

end Schedule

namespace Plan

variable (P : Plan) (seg : Nat → BitVec 64) {C : Type} [LawfulIntegralDomain C] [DecidableEq C]
variable (φ : C → Q) (LP : LevelPlan) (g : C) (a : Nat)

/-- The state after the second message. -/
abbrev Z (C : Type) := (V C × Q) × Aux

/-! ## The forests -/

/-- The column variables of the forests: level 0's, `n - r0`. -/
def nC : Nat := LP.mAt P.n 0

/-- The number of forests: two per nonterminal level and the terminal level's left forest. -/
def _root_.Dsig.Spine.IntMulBitzChain.LevelPlan.nT : Nat := 2 * LP.t + 1

/-- Level `l`'s row count (`(lev l).Y`, independent of the state). -/
def YAt (l : Nat) : Nat := if l = 0 then 2 ^ LP.r0 * P.slots else LP.W * 2 ^ LP.eAt (l - 1)

/-- Forest `t`'s depth: `⌈log₂ Y_l⌉` for a left forest, `⌈log₂ W⌉` for a right one, each rounded
up to a multiple of the arity's `a` (the padded leaves are `1`, `leafT`). -/
def dT (t : Nat) : Nat := if t % 2 = 0 then roundUp a (clog (P.YAt LP (t / 2))) else roundUp a (clog LP.W)

/-- Forest `t`'s leaf table on `nC + d t` variables, column low: the left forest of level `l`
(`t = 2 l`) has the leaves `sel(x_(y,j), g^(a_y))`, the right forest (`t = 2 l + 1`) the leaves
`sel(x'_(h,j), g^(2^h))`; `1` outside the level's rows and columns. -/
def leafT (z : Z C) (t i : Nat) : C :=
  if t % 2 = 0 then
    (if i / 2 ^ P.nC LP < (P.levOf seg φ LP z (t / 2)).Y ∧ i % 2 ^ P.nC LP < (P.levOf seg φ LP z (t / 2)).C then
      sel ((P.levOf seg φ LP z (t / 2)).x (i / 2 ^ P.nC LP) (i % 2 ^ P.nC LP))
        (npow g ((P.levOf seg φ LP z (t / 2)).a (i / 2 ^ P.nC LP)))
    else one)
  else
    (if i / 2 ^ P.nC LP < LP.W ∧ i % 2 ^ P.nC LP < (P.levOf seg φ LP z (t / 2)).C then
      sel (z.2.bits (t / 2) (i / 2 ^ P.nC LP) (i % 2 ^ P.nC LP)) (npow g (2 ^ (i / 2 ^ P.nC LP)))
    else one)

/-- The forests of a state, as one batch. -/
def forests (z : Z C) : Trees C := ⟨P.nC LP, LP.nT, P.leafT seg φ LP g z, P.dT LP a⟩

/-- The same batch with no leaves: its shape. -/
def forests0 : Trees C := ⟨P.nC LP, LP.nT, fun _ _ => one, P.dT LP a⟩

/-- The deepest forest. -/
def DT : Nat := maxDepth (P.dT LP a) (LP.nT)

/-- The batched tree GKR's layers: each takes `a` levels. -/
def nL : Nat := P.DT LP a / a

/-- The terminal roots `g^(T_j)` (`1` past the terminal columns). -/
def tgt (z : Z C) (j : Nat) : C := if j < (P.levOf seg φ LP z LP.t).C then npow g (z.2.T j) else one

/-- Level `l`'s root difference over the columns: left root minus right root, terminal: left root
minus `g^(T_j)`. -/
def rd (z : Z C) (l : Nat) : Nat → C :=
  if l < LP.t then fun j => sub ((P.forests seg φ LP g a z).root (2 * l) j) ((P.forests seg φ LP g a z).root (2 * l + 1) j)
  else fun j => sub ((P.forests seg φ LP g a z).root (2 * LP.t) j) (P.tgt seg φ LP g z j)

/-- **The parity claims**: per nonterminal level and column, `Σ_y (a_y mod 2) x_(y,j) = x'_(0,j)`
mod 2; per terminal column, `= T_j` mod 2. Claims on the bit tables for the linear stage. -/
def parityOK (z : Z C) : Bool :=
  (List.range LP.t).all (fun l => (List.range (P.levOf seg φ LP z l).C).all fun j =>
      decide (colSum (fun y => (P.levOf seg φ LP z l).a y % 2) (P.levOf seg φ LP z l).x
        (P.levOf seg φ LP z l).Y j % 2 = if z.2.bits l 0 j then 1 else 0))
    && (List.range (P.levOf seg φ LP z LP.t).C).all fun j =>
      decide (colSum (fun y => (P.levOf seg φ LP z LP.t).a y % 2) (P.levOf seg φ LP z LP.t).x
        (P.levOf seg φ LP z LP.t).Y j % 2 = z.2.T j % 2)

/-- What the binary part carries: the front's lengths and the parity claims. -/
def side (z : Z C) : Bool := P.okV z.1.1 && P.parityOK seg φ LP z

/-- The claims after the second message: the side claims and every root difference vanishing. -/
def forestIn (z : Z C) : Bool :=
  P.side seg φ LP z && (List.range (LP.t + 1)).all fun l => allZero (P.rd seg φ LP g a z l) (P.nC LP)

/-- Step 7's message (tag `4`): the sent root of every nonterminal level, as the claims of both
of its forests; the terminal forest's claim is `g^T`'s extension at `κ`, computed. -/
def rootState (o : Z C × List C) (msg : List C) : Option (Z C × BT C) :=
  some (o.1, (o.2, fun t => if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2,
    fun t => (o.2, if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2)))

/-- **The receiver of protocol v4** with gates of arity `2^a` in its batched tree GKR. -/
noncomputable def chainV4 (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    Red C Unit (Z C × BT C) :=
  ((((P.frontRed seg φ dec F).comp
    (Red.step 3 (P.auxCheck φ LP bits decAux) (P.frontOut seg φ))).comp
    (vzeroRed (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g a z l) (P.side seg φ LP))).comp
    (Red.step 4 (P.rootState seg φ LP g)
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g a o.1 l) o.2 = zero))))).comp
    (Red.param (batchTreeRedA (P.forests0 (C := C) LP a) a 5 6 0 (P.nL LP a)).N
      (batchTreeRedA (P.forests0 (C := C) LP a) a 5 6 0 (P.nL LP a)).deg (P.side seg φ LP)
      (fun z => batchTreeRedA (P.forests seg φ LP g a z) a 5 6 0 (P.nL LP a)))

/-- **The output claim**: the side claims (lengths, parities) and every forest's leaf claim. -/
def chainOut (o : Z C × BT C) : Bool :=
  P.side seg φ LP o.1 && (P.forests seg φ LP g a o.1).inAt (0 + a * P.nL LP a) o.2

/-! ## The roots -/

theorem nC_le (l : Nat) : LP.mAt P.n l ≤ P.nC LP := by
  have : LP.off 0 = 0 := rfl
  unfold nC LevelPlan.mAt; omega

omit [LawfulIntegralDomain C] [DecidableEq C] in
theorem lev_C (z : Z C) (l : Nat) : (P.levOf seg φ LP z l).C = 2 ^ LP.mAt P.n l := by
  show (P.lev LP seg _ _ _ l).C = _
  cases l <;> rfl

omit [LawfulIntegralDomain C] [DecidableEq C] in
theorem lev_Y (z : Z C) (l : Nat) : (P.levOf seg φ LP z l).Y = P.YAt LP l := by
  show (P.lev LP seg _ _ _ l).Y = _
  cases l with
  | zero => rfl
  | succ l => simp [YAt, lev]

omit [LawfulIntegralDomain C] [DecidableEq C] in
theorem lev_C_le (z : Z C) (l : Nat) : (P.levOf seg φ LP z l).C ≤ 2 ^ P.nC LP := by
  rw [lev_C]; exact Nat.pow_le_pow_right (by decide) (P.nC_le LP l)

omit [DecidableEq C] in
theorem root_eq (z : Z C) (t j : Nat) :
    (P.forests seg φ LP g a z).root t j = prodTo (fun i => P.leafT seg φ LP g z t (j + 2 ^ P.nC LP * i)) (2 ^ P.dT LP a t) := by
  show lay _ (P.nC LP) (P.dT LP a t) j = _
  rw [lay_prod]
  rfl

omit [DecidableEq C] in
theorem prod_guard (f : Nat → C) (Y d : Nat) (hY : Y ≤ 2 ^ d) (c : Bool) :
    prodTo (fun i => if i < Y ∧ c = true then f i else one) (2 ^ d)
      = if c = true then prodTo f Y else one := by
  cases c
  · simp only [Bool.false_eq_true, and_false, ite_false]
    exact Dsig.Spine.IntMulSound.prodTo_one' _
  · simp only [and_true, ite_true]
    rw [prodTo_stop _ Y (fun i hi => ite_eq_right (by omega)) _ hY]
    exact prodTo_congr _ fun i hi => ite_eq_left hi

omit [DecidableEq C] in
/-- **A left forest's root** at a column of its level is the product of its leaves: `g` to the
column's partial sum. -/
theorem root_left (ha : 0 < a) (z : Z C) (l j : Nat) (hj : j < (P.levOf seg φ LP z l).C) :
    (P.forests seg φ LP g a z).root (2 * l) j
      = leafProd (fun y => (P.levOf seg φ LP z l).x y j) (fun y => npow g ((P.levOf seg φ LP z l).a y))
          (P.levOf seg φ LP z l).Y := by
  have hj' : j < 2 ^ P.nC LP := Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l)
  rw [P.root_eq seg φ LP g a z _ j, leafProd_eq]
  have h2 : 2 * l % 2 = 0 := by omega
  have h3 : 2 * l / 2 = l := by omega
  have e : ∀ i, P.leafT seg φ LP g z (2 * l) (j + 2 ^ P.nC LP * i)
      = if i < (P.levOf seg φ LP z l).Y ∧ decide (j < (P.levOf seg φ LP z l).C) = true then
          sel ((P.levOf seg φ LP z l).x i j) (npow g ((P.levOf seg φ LP z l).a i)) else one := by
    intro i
    simp only [leafT, h2, h3, ite_true, lo_mod _ _ _ hj', lo_div _ _ _ hj', decide_eq_true_eq]
  rw [prodTo_congr _ (fun i _ => e i), prod_guard _ _ _ (by
    rw [lev_Y, dT, ite_eq_left h2, h3]
    exact Nat.le_trans (le_two_pow_clog _) (Nat.pow_le_pow_right (by decide) (le_roundUp ha _))), ite_eq_left (decide_eq_true hj)]

omit [DecidableEq C] in
/-- **A right forest's root** at a column of its level: `g` to the committed expansion. -/
theorem root_right (ha : 0 < a) (z : Z C) (l j : Nat) (hj : j < (P.levOf seg φ LP z l).C) :
    (P.forests seg φ LP g a z).root (2 * l + 1) j
      = leafProd (fun h => z.2.bits l h j) (fun h => npow g (2 ^ h)) LP.W := by
  have hj' : j < 2 ^ P.nC LP := Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l)
  rw [P.root_eq seg φ LP g a z _ j, leafProd_eq]
  have h2 : ¬ (2 * l + 1) % 2 = 0 := by omega
  have h3 : (2 * l + 1) / 2 = l := by omega
  have e : ∀ i, P.leafT seg φ LP g z (2 * l + 1) (j + 2 ^ P.nC LP * i)
      = if i < LP.W ∧ decide (j < (P.levOf seg φ LP z l).C) = true then
          sel (z.2.bits l i j) (npow g (2 ^ i)) else one := by
    intro i
    simp only [leafT, h2, h3, ite_false, lo_mod _ _ _ hj', lo_div _ _ _ hj', decide_eq_true_eq]
  rw [prodTo_congr _ (fun i _ => e i), prod_guard _ _ _ (by
    rw [dT, ite_eq_right h2]
    exact Nat.le_trans (le_two_pow_clog _) (Nat.pow_le_pow_right (by decide) (le_roundUp ha _))), ite_eq_left (decide_eq_true hj)]

/-! ## Step 6 -/

/-- **Step 6 is sound**: the terminal check, the side claims and every root difference vanishing
give the front's output claim (`aux_sound`). Hypotheses: `hb`, `h` by the generator's order
certificate; `hOK` by the plan's public check; `ha` by the arity parameter. -/
theorem auxStep_sound (ha : 0 < a) {bits : Nat} (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits)
    (decAux : List C → Aux) :
    (Red.step 3 (P.auxCheck φ LP bits decAux) (P.frontOut seg φ)).Sound (P.frontOut seg φ)
      (P.forestIn seg φ LP g a) :=
  Red.step_sound 3 _ _ _ fun x msg z hc hout => by
    have hz : z.1 = x := by
      unfold auxCheck at hc; split at hc
      · cases hc; rfl
      · cases hc
    simp only [forestIn, side, parityOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hout
    obtain ⟨⟨hok, hpar, htpar⟩, hzero⟩ := hout
    have hroots : ∀ l, l < LP.t + 1 → ∀ j, j < 2 ^ P.nC LP → P.rd seg φ LP g a z l j = zero := fun l hl =>
      (allZero_iff _ _).1 (hzero l hl)
    refine P.aux_sound seg φ LP hb h hOK decAux x msg z hc (hz ▸ hok) ?_ hpar ?_ htpar
    · intro l hl j hj
      have e := hroots l (by omega) j (Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l))
      simp only [rd, ite_eq_left hl] at e
      rw [← P.root_left seg φ LP g a ha z l j hj, ← P.root_right seg φ LP g a ha z l j hj]
      exact eq_of_sub_eq_zero e
    · intro j hj
      have e := hroots LP.t (by omega) j (Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z LP.t))
      simp only [rd, Nat.lt_irrefl, ite_false] at e
      rw [← P.root_left seg φ LP g a ha z LP.t j hj]
      have := eq_of_sub_eq_zero e
      rw [this, tgt, ite_eq_left hj]

/-! ## Step 7 -/

theorem rootStep_sound :
    (Red.step 4 (P.rootState seg φ LP g)
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g a o.1 l) o.2 = zero)))).Sound
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g a o.1 l) o.2 = zero)))
      (fun zb => P.side seg φ LP zb.1 && (P.forests seg φ LP g a zb.1).inAt 0 zb.2) :=
  Red.step_sound 4 _ _ _ fun o msg zb hb hout => by
    cases hb
    simp only [Bool.and_eq_true] at hout
    obtain ⟨hside, hin⟩ := hout
    have hlen := ((P.forests seg φ LP g a o.1).inAt_iff 0 _).1 hin
    have hr : ∀ t, t < LP.nT → (if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2)
        = mle ((P.forests seg φ LP g a o.1).root t) o.2 := fun t ht =>
      (P.forests seg φ LP g a o.1).inAt_zero_root _ hin (fun _ => rfl) t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hside, by have := hlen.1; simp only [Nat.add_zero] at this; exact this⟩, fun l hl => ?_⟩
    by_cases hlt : l < LP.t
    · simp only [rd, ite_eq_left hlt]
      rw [mle_sub, ← hr (2 * l) (by unfold LevelPlan.nT; omega), ← hr (2 * l + 1) (by unfold LevelPlan.nT; omega),
        ite_eq_left (by omega), ite_eq_left (by omega), show 2 * l / 2 = l by omega,
        show (2 * l + 1) / 2 = l by omega, LawfulCommRing.sub_self]
    · simp only [rd, ite_eq_right hlt]
      rw [mle_sub, ← hr (2 * LP.t) (by unfold LevelPlan.nT; omega), ite_eq_right (by omega), LawfulCommRing.sub_self]

/-! ## The chain -/

omit [LawfulIntegralDomain C] [DecidableEq C] in
theorem dvd_dT (t : Nat) : a ∣ P.dT LP a t := by
  unfold dT; split <;> exact dvd_roundUp _ _

omit [LawfulIntegralDomain C] [DecidableEq C] in
theorem dvd_maxDepth : ∀ T, a ∣ maxDepth (P.dT LP a) T
  | 0 => Nat.dvd_zero _
  | T + 1 => by
    show a ∣ max (maxDepth (P.dT LP a) T) (P.dT LP a T)
    rw [Nat.max_def]; split
    · exact P.dvd_dT LP a T
    · exact dvd_maxDepth T

omit [LawfulIntegralDomain C] [DecidableEq C] in
/-- The layers reach the deepest forest: `a · nL = DT`. -/
theorem mul_nL : a * P.nL LP a = P.DT LP a := Nat.mul_div_cancel' (P.dvd_maxDepth LP a _)

omit [DecidableEq C] in
theorem forests_eq (z : Z C) : P.forests seg φ LP g a z = { P.forests0 (C := C) LP a with L := P.leafT seg φ LP g z } := rfl

/-- **The receiver of protocol v4 is round-by-round sound**: from "every group's residual vanishes
on every row" to the side claims (lengths, parities) and every forest's leaf claim. Hypotheses:
`enumQ` enumerates `F_q` (`IntMulBitzLift.enumQ`); `hfib` bounds `φ`'s fibres
(`IntMulBitzLift.fib_phiQ320`, `F = 2^145` at `GF(2^320)`; `fib_phiQ192`, `F = 2^17` at
`GF(2^192)`); `hb`, `h` by the challenge field's generator certificate (`ChallengeField.bits_pos`,
`generator_hasOrder`); `hOK` by the level plan's public check (`Plan.LevelOK`, decidable); `ha` by
the arity parameter. -/
theorem chainV4_sound (ha : 0 < a) (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) :
    (P.chainV4 seg φ LP g a dec F bits decAux).Sound (P.frontIn seg) (P.chainOut seg φ LP g a) := by
  have s1 := P.frontRed_sound seg φ dec F Dsig.Spine.IntMulBitzLift.enumQ
    Dsig.Spine.IntMulBitzLift.enumQ_nodup Dsig.Spine.IntMulBitzLift.mem_enumQ hfib
  have s2 := P.auxStep_sound seg φ LP g a ha hb h hOK decAux
  have s3 := vzeroRed_sound (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g a z l) (P.side seg φ LP)
  have s4 := P.rootStep_sound seg φ LP g a
  have s5 := Red.param_sound (N := (batchTreeRedA (P.forests0 (C := C) LP a) a 5 6 0 (P.nL LP a)).N)
    (deg := (batchTreeRedA (P.forests0 (C := C) LP a) a 5 6 0 (P.nL LP a)).deg) (ok := P.side seg φ LP)
    (ρ := fun z => batchTreeRedA (P.forests seg φ LP g a z) a 5 6 0 (P.nL LP a))
    (inA := fun z => (P.forests seg φ LP g a z).inAt 0)
    (outB := fun z => (P.forests seg φ LP g a z).inAt (0 + a * P.nL LP a))
    (fun z => by rw [forests_eq]; exact (batchTreeRedA_shape _ _ a 5 6 (P.nL LP a) 0).1)
    (fun z => by rw [forests_eq]; exact (batchTreeRedA_shape _ _ a 5 6 (P.nL LP a) 0).2)
    (fun z => batchTreeRedA_sound _ a 5 6 ha (fun t _ => P.dvd_dT LP a t) (P.nL LP a) 0 (Nat.dvd_zero _))
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s1 s2) s3) s4) s5

/-- **The output claim read as leaf claims**: the side claims, and for every forest its leaf
claim (the leaf table's extension at the forest's own point equals its claimed value). -/
theorem chainOut_iff (o : Z C × BT C) :
    P.chainOut seg φ LP g a o = true ↔ P.side seg φ LP o.1 = true ∧ o.2.1.length = P.nC LP + P.DT LP a ∧
      ∀ t, t < LP.nT → treeIn (P.leafT seg φ LP g o.1 t) (P.nC LP + P.dT LP a t) 0 (o.2.2.2 t) = true := by
  unfold chainOut
  rw [Bool.and_eq_true, Nat.zero_add, P.mul_nL LP a, (P.forests seg φ LP g a o.1).inAt_leaves (P.DT LP a) o.2
    (fun t ht => le_maxDepth (P.dT LP a) LP.nT t ht)]
  rfl

theorem chainV4_degSum (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    degSum (P.chainV4 seg φ LP g a dec F bits decAux).deg 0 (P.chainV4 seg φ LP g a dec F bits decAux).N
      = errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) LP.nT a (P.nL LP a) := by
  have hstep : ∀ {A B : Type} (k : Nat) (f : A → List C → Option B) (inA : A → Bool),
      degSum (Red.step (R := C) k f inA).deg 0 (Red.step (R := C) k f inA).N = 0 := fun _ _ _ => rfl
  have hvz : degSum (vzeroRed (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g a z l) (P.side seg φ LP)).deg 0
      (vzeroRed (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g a z l) (P.side seg φ LP)).N = P.nC LP := by
    show degSum (fun _ => 1) 0 (P.nC LP) = _
    rw [degSum_const _ 1 (P.nC LP) 0 (fun _ _ => rfl), Nat.mul_one]
  have htr := batchTreeRedA_degSum (P.forests0 (C := C) LP a) a 5 6 (P.nL LP a) 0
  simp only [chainV4, Red.comp_degSum, Red.param_degSum, P.frontRed_degSum, hstep, hvz, htr]
  unfold errorNumeratorV4 forests0
  simp only [Nat.add_zero]

/-- **The multiplier's v4 soundness, counted.** For every plan whose rows fit (`hP`, the shape
check of `IntMulCo::new`) and whose shapes' sides stay below `q` (`hq`), every level plan passing
its public check (`hOK`), every gate arity `2^a` (`ha`), every committed segment on which some row
of some group is not exact, every decoding of the messages, every prover strategy `Pr` and every
duplicate-free list `S` of challenges: the challenge tuples on which the receiver accepts with true
output claims (lengths, parities, leaf claims) number at most `errorNumeratorV4 · |S|^N / |S|`.
Hypotheses: `hfib`, `hb`, `h` as in `chainV4_sound`; `hP`, `hq`, `hOK` decidable for a concrete
plan. -/
theorem chainV4_count (ha : 0 < a) (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List C) (hS : S.Nodup) (Pr : Strat C) :
    ((tuples S (P.chainV4 seg φ LP g a dec F bits decAux).N).filter
        ((P.chainV4 seg φ LP g a dec F bits decAux).accepts (P.chainOut seg φ LP g a) Pr ())).length * S.length
      ≤ errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) LP.nT a (P.nL LP a)
          * S.length ^ (P.chainV4 seg φ LP g a dec F bits decAux).N := by
  have hc := Red.count (P.chainV4_sound seg φ LP g a ha dec F decAux hfib hb h hOK) S hS Pr ()
    (P.front_input_false seg hP hq hbad)
  rwa [P.chainV4_degSum] at hc

theorem chainV4_N (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    1 ≤ (P.chainV4 seg φ LP g a dec F bits decAux).N := by
  simp only [chainV4, frontRed, Red.comp_N]
  show 1 ≤ _ + _ + _ + _ + 1 + _ + _ + _ + _
  omega

/-- **The multiplier's v4 soundness**, as a fraction of the `|S|^N` challenge tuples: at most
`errorNumeratorV4 · |S|^(N - 1)` of them make the receiver accept with true output claims.
Hypotheses as for `chainV4_count`. -/
theorem chainV4_count' (ha : 0 < a) (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List C) (hS : S.Nodup) (Pr : Strat C) :
    ((tuples S (P.chainV4 seg φ LP g a dec F bits decAux).N).filter
        ((P.chainV4 seg φ LP g a dec F bits decAux).accepts (P.chainOut seg φ LP g a) Pr ())).length
      ≤ errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) LP.nT a (P.nL LP a)
          * S.length ^ ((P.chainV4 seg φ LP g a dec F bits decAux).N - 1) := by
  have hc := P.chainV4_count seg φ LP g a ha dec F decAux hfib hb h hOK hP hq hbad S hS Pr
  obtain ⟨N', hN'⟩ : ∃ N', (P.chainV4 seg φ LP g a dec F bits decAux).N = N' + 1 :=
    ⟨(P.chainV4 seg φ LP g a dec F bits decAux).N - 1, by
      have := P.chainV4_N seg φ LP g a dec F bits decAux; omega⟩
  rw [hN'] at hc ⊢
  rw [Nat.add_sub_cancel]
  cases S with
  | nil => simp [tuples]
  | cons c S' =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (by simp)

/-! ## The degree schedule -/

/-- **The degree schedule of the v4 receiver**, one entry per challenge in protocol order, as a
function of its parameters: the plan `P` (rows `2^n`, `G` groups, `M` runs), the level plan
`LP = ⟨r0, W, es⟩` (`nC = n - r0` column variables, `2 |es| + 1` forests, depths `⌈log₂ Y_l⌉` and
`⌈log₂ W⌉` rounded up to multiples of `a`), the gate arity `2^a` and the fibre bound `F` of the
map to `F_q`: `τ` (`n` × `F`), the stage's coins (`b = ⌈log₂ G⌉` × `F`) and rounds (`n` × `3 F`),
`λ` (`F (M - 1)`), `κ` (`nC` × `1`), the batched tree GKR (`treeSched`). The field width `bits`,
the generator and the decoders do not enter it (`chainV4_sched`); its sum is `errorNumeratorV4`
(`chainV4_degSum`). -/
def chainV4Sched (a F : Nat) : List Nat :=
  List.replicate P.n F ++ List.replicate P.bq F ++ List.replicate P.n (3 * F) ++ [F * (P.Mseg - 1)]
    ++ List.replicate (P.nC LP) 1 ++ treeSched LP.nT a (P.nC LP) (P.nL LP a)

/-- **`chainV4Sched` is the receiver's schedule**: it has one entry per challenge of
`chainV4`, and entry `i` is the receiver's flip bound at challenge `i`. -/
theorem chainV4_sched (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    (P.chainV4 seg φ LP g a dec F bits decAux).Sched (P.chainV4Sched LP a F) := by
  have hs : ∀ {A B : Type} (k : Nat) (f : A → List C → Option B) (inA : A → Bool),
      (Red.step (R := C) k f inA).Sched [] := fun _ _ _ => Red.Sched.step _ _ _
  have ht := batchTreeRedA_sched (P.forests0 (C := C) LP a) a 5 6 (P.nL LP a) 0
  have h1 := (Red.Sched.const (vzeroRedM φ F P.n P.G (fun _ g => (P.grp g).resid seg) (fun _ => true))
    P.n F rfl fun _ _ => rfl).comp (hs 0 P.tauCheck (fun o => true && decide (o.2.length = P.n)
      && (List.range P.G).all (fun g => decide (mle ((P.grp g).resid seg) (o.2.map φ) = zero))))
  have hst : (Dsig.Spine.MappedSumcheck.stageRedM φ dec F P.bq P.n (fun _ => 3) (P.famsOf seg φ)).Sched
      (List.replicate P.bq (F * 1) ++ ([] ++ List.replicate P.n (F * 3))) := by
    unfold Dsig.Spine.MappedSumcheck.stageRedM
    exact (Red.Sched.const _ P.bq (F * 1) rfl fun _ _ => rfl).comp
      ((hs _ _ _).comp (Red.Sched.const _ P.n (F * 3) rfl fun _ _ => rfl))
  refine Red.Sched.eq (by
    unfold chainV4 frontRed
    exact (((((((h1.comp hst).comp (hs _ _ _)).comp (Red.Sched.const _ 1 (F * (P.Mseg - 1)) rfl fun _ _ => rfl)).comp
      (hs _ _ _)).comp (Red.Sched.const _ (P.nC LP) 1 rfl fun _ _ => rfl)).comp (hs _ _ _)).comp
      (Red.Sched.param ht _ _))) ?_
  simp only [chainV4Sched, forests0, Nat.add_zero, List.append_nil, List.nil_append, List.append_assoc,
    Nat.mul_one, List.replicate_one, List.singleton_append, Nat.mul_comm F 3]

end Plan

open Dsig.BinField (bin320) in
/-- **The v4 multiplier at `GF(2^320)`**: `chainV4_count'` with the challenges read in `F_q` by
`phiQ` (the low 176 bits modulo `q`, at most `2^145` drawn values a residue,
`IntMulBitzLift.fib_phiQ320`), the field's generator `1 + XY` of order `2^320 - 1` and gates of
arity `2^a`. Hypotheses: `hOK`, `hP`, `hq` the plan's public checks (decidable); `ha` the arity. -/
theorem chainV4_count_bin320 (P : Plan) (seg : Nat → BitVec 64) (LP : LevelPlan) (a : Nat) (ha : 0 < a)
    (dec : List bin320.E → List Q) (decAux : List bin320.E → Aux)
    (hOK : P.LevelOK LP bin320.bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List bin320.E) (hS : S.Nodup) (Pr : Strat bin320.E) :
    ((tuples S (P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator a dec (2 ^ 145) bin320.bits decAux).N).filter
        ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator a dec (2 ^ 145) bin320.bits decAux).accepts
          (P.chainOut seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator a) Pr ())).length
      ≤ errorNumeratorV4 (2 ^ 145) P.n P.bq P.Mseg (P.nC LP) LP.nT a (P.nL LP a)
          * S.length ^ ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator a dec (2 ^ 145)
              bin320.bits decAux).N - 1) :=
  P.chainV4_count' seg _ LP _ a ha dec (2 ^ 145) decAux Dsig.Spine.IntMulBitzLift.fib_phiQ320 bin320.bits_pos
    bin320.generator_hasOrder hOK hP hq hbad S hS Pr

open Dsig.BinField (bin192) in
/-- **The v4 multiplier at `GF(2^192)`**: `chainV4_count'` with the challenges read in `F_q` by
`phiQ` (the low 176 bits modulo `q`, at most `2^17` drawn values a residue,
`IntMulBitzLift.fib_phiQ192`), the field's generator `X^3 + Z` of order `2^192 - 1` and gates of
arity `2^a`. Hypotheses: `hOK`, `hP`, `hq` the plan's public checks (decidable); `ha` the arity. -/
theorem chainV4_count_bin192 (P : Plan) (seg : Nat → BitVec 64) (LP : LevelPlan) (a : Nat) (ha : 0 < a)
    (dec : List bin192.E → List Q) (decAux : List bin192.E → Aux)
    (hOK : P.LevelOK LP bin192.bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List bin192.E) (hS : S.Nodup) (Pr : Strat bin192.E) :
    ((tuples S (P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator a dec (2 ^ 17) bin192.bits decAux).N).filter
        ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator a dec (2 ^ 17) bin192.bits decAux).accepts
          (P.chainOut seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator a) Pr ())).length
      ≤ errorNumeratorV4 (2 ^ 17) P.n P.bq P.Mseg (P.nC LP) LP.nT a (P.nL LP a)
          * S.length ^ ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator a dec (2 ^ 17)
              bin192.bits decAux).N - 1) :=
  P.chainV4_count' seg _ LP _ a ha dec (2 ^ 17) decAux Dsig.Spine.IntMulBitzLift.fib_phiQ192 bin192.bits_pos
    bin192.generator_hasOrder hOK hP hq hbad S hS Pr

/-! ## A plan that passes the checks

One group of four `64 × 64 → 128` product rows on a `2^12` row cube (`256` slots a row) with the
WORD level plan of the design: trees of `2^12` leaves (`r0 = 4`), `W = 192`, one nonterminal level
handing on `4` column bits, at `GF(2^192)`. The plan's checks do not depend on the arity; at binary
gates (`a = 1`) and four-child gates (`a = 2`) the forests' depths are `12, 8, 12` (the left
forests' `⌈log₂ 4096⌉ = ⌈log₂ 3072⌉ = 12`, the right forest's `⌈log₂ 192⌉ = 8`, all even), so both
run `12 / a` layers. -/

/-- The WORD shape with arbitrary row count, segment and wiring. The address
function has no bearing on the two maxima. -/
def wordProductPlan (n m d count : Nat) (rd : Nat → Nat → Nat → Nat) : Plan :=
  ⟨n, m, d, [⟨count, [(1, 64, 64)], [(1, 128)], rd⟩]⟩

theorem wordProductPlan_fitsQ (n m d count : Nat) (rd : Nat → Nat → Nat → Nat) :
    (wordProductPlan n m d count rd).FitsQ := by
  intro g hg
  change g < 1 at hg
  have : g = 0 := by omega
  subst g
  simp only [Plan.grp, wordProductPlan, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    Option.getD_some, Shape.pmax, Shape.lmax, Shape.K, Shape.J, Shape.u, Shape.v, Shape.la,
    Shape.lb, Shape.lc]
  decide

/-- A nonzero error in a WORD row falsifies the actual front claim, with only
the plan's row and address checks left to the caller. -/
theorem wordProductPlan_front (n m d count : Nat) (rd : Nat → Nat → Nat → Nat)
    (seg : Nat → BitVec 64) (ok : (wordProductPlan n m d count rd).OK)
    (bad : ∃ x, x < count ∧
      prodsVal seg (((wordProductPlan n m d count rd).grp 0).row x).prods ≠
      linsVal seg (((wordProductPlan n m d count rd).grp 0).row x).lins) :
    (wordProductPlan n m d count rd).frontIn seg () = false :=
  Plan.front_input_false _ seg ok (wordProductPlan_fitsQ n m d count rd) ⟨0, Nat.zero_lt_succ _, bad⟩

/-- A `64 × 64 → 128` product row group of four rows on a `2^12` row cube. -/
def wordPlan : Plan := ⟨12, 1, 3, [⟨4, [(1, 64, 64)], [(1, 128)], fun _ _ _ => 0⟩]⟩

/-- Its level plan: `r0 = 4`, `W = 192`, `es = [4]`. -/
def wordLevels : Dsig.Spine.IntMulBitzChain.LevelPlan := ⟨4, 192, [4]⟩

example : wordPlan.LevelOK wordLevels 192 ∧ wordPlan.FitsQ ∧ wordPlan.OK := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Plan.LevelOK; decide
  · exact wordProductPlan_fitsQ 12 1 3 4 (fun _ _ _ => 0)
  · unfold Plan.OK Shape.OK; decide

example : (List.range wordLevels.nT).map (wordPlan.dT wordLevels 1) = [12, 8, 12]
    ∧ (List.range wordLevels.nT).map (wordPlan.dT wordLevels 2) = [12, 8, 12]
    ∧ wordPlan.nL wordLevels 1 = 12 ∧ wordPlan.nL wordLevels 2 = 6 := by decide

end Dsig.Spine.IntMulSound

#assert_std_axioms Dsig.Spine.IntMulSound.Plan.chainV4_sound Dsig.Spine.IntMulSound.Plan.chainV4_degSum
  Dsig.Spine.IntMulSound.Plan.chainV4_count Dsig.Spine.IntMulSound.Plan.chainV4_count'
  Dsig.Spine.IntMulSound.Plan.chainOut_iff Dsig.Spine.IntMulSound.Plan.auxStep_sound
  Dsig.Spine.IntMulSound.Plan.rootStep_sound Dsig.Spine.IntMulSound.chainV4_count_bin320
  Dsig.Spine.IntMulSound.chainV4_count_bin192 Dsig.Spine.IntMulSound.batchTreeRedA_shape
  Dsig.Spine.IntMulSound.Plan.chainV4_sched Dsig.Spine.IntMulSound.batchTreeRedA_sched
