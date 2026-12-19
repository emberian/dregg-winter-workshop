import Dsig.Spine.IntMulBitzChainLevels
import Dsig.Spine.IntMulBitzLift
import Dsig.BinField.ChallengeField

/-!
# `Dsig.Spine.IntMulBitzChain` — the v4 multiplier (multi-level BitZ) as one counted reduction

Protocol v4 of `dsig_slab::intmul::IntMulCo` (`~/.dww-xbus/mulfam/design-v4.md`) on the row groups
of a `Plan` over the committed segment `seg`, the level plan `LP` (`LevelPlan`), challenges drawn
in a ring `C` (`GF(2^320)` or `GF(2^192)`) and read in `F_q` through `φ`, a generator `g ∈ C` of
order `2^bits - 1`. `Plan.chainV4` is the receiver, in protocol order:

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
   `sel(x'_(h,j), g^(2^h))`; `batchTreeRed`, tags `5`, `6`), the trees chosen by the state
   (`Red.param`: their leaves depend on `ρ`, `λ` and the second message).

**Input and output claims.** The input claim (`Plan.frontIn`) is that every group's residual
vanishes on every row. The output claim (`Plan.chainOut`) is: the lengths of `τ` and `ρ`, every
parity claim (`parityOK`: `Σ_y (a_y mod 2) x_(y,j) = x'_(0,j)` mod 2 per level and column,
terminal: `= T_j` mod 2), and every forest's leaf claim (`chainOut_iff`: the leaf table's
extension at its point), all of them claims on the bit tables (the operand words read in place
and the second message's table) for the linear stage.

* `chainV4_sound`: round by round from the input claim to the output claim.
* `chainV4_degSum`: the flips sum to `errorNumeratorV4 F n b M nC T D =
  F (n + b + 3 n + M - 1) + nC + batchNumerator T nC D`.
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
open Dsig.Spine.IntMulExponent (HasOrder leafProd sel batchNumerator)
open Dsig.Compiler.SlabSum (order prodsVal linsVal)
open Dsig.BinField (npow)

set_option autoImplicit false

namespace Dsig.Spine.IntMulBitzChain

/-- **The error numerator of protocol v4**: the front over `F_q` (`F` drawn values a residue;
`n` zero-check rounds, `b` stage coins, `3 n` for the stage's cubic rounds, `M - 1` for `λ` over
`M` runs) and the binary part (`nC` root-difference coordinates and the batched tree GKR over
`T` forests, `nC` column variables and `D` layers). The linear stage's own error is added where the
output claims are fed to it. -/
def errorNumeratorV4 (F n b M nC T D : Nat) : Nat :=
  F * (n + b + 3 * n + (M - 1)) + nC + batchNumerator T nC D

end Dsig.Spine.IntMulBitzChain

namespace Dsig.Spine.IntMulSound

/-! ## Trees that differ only in their leaves run the same receiver -/

section SameShape

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem batchTreeRed_shape (F : Trees R) (L : Nat → Nat → R) (tagR tagC : Nat) :
    ∀ k l, (batchTreeRed { F with L := L } tagR tagC l k).N = (batchTreeRed F tagR tagC l k).N
      ∧ (batchTreeRed { F with L := L } tagR tagC l k).deg = (batchTreeRed F tagR tagC l k).deg
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, l => by
    obtain ⟨hN, hd⟩ := batchTreeRed_shape F L tagR tagC k (l + 1)
    refine ⟨?_, ?_⟩
    · show (Trees.layer { F with L := L } tagR tagC l).N + (batchTreeRed { F with L := L } tagR tagC (l + 1) k).N
        = (Trees.layer F tagR tagC l).N + (batchTreeRed F tagR tagC (l + 1) k).N
      rw [hN]; rfl
    · show (fun i => if i < (Trees.layer { F with L := L } tagR tagC l).N then (Trees.layer { F with L := L } tagR tagC l).deg i
          else (batchTreeRed { F with L := L } tagR tagC (l + 1) k).deg (i - (Trees.layer { F with L := L } tagR tagC l).N))
        = (fun i => if i < (Trees.layer F tagR tagC l).N then (Trees.layer F tagR tagC l).deg i
          else (batchTreeRed F tagR tagC (l + 1) k).deg (i - (Trees.layer F tagR tagC l).N))
      rw [hd]; rfl

end SameShape

namespace Plan

variable (P : Plan) (seg : Nat → BitVec 64) {C : Type} [LawfulIntegralDomain C] [DecidableEq C]
variable (φ : C → Q) (LP : LevelPlan) (g : C)

/-- The state after the second message. -/
abbrev Z (C : Type) := (V C × Q) × Aux

/-! ## The forests -/

/-- The column variables of the forests: level 0's, `n - r0`. -/
def nC : Nat := LP.mAt P.n 0

/-- The number of forests: two per nonterminal level and the terminal level's left forest. -/
def _root_.Dsig.Spine.IntMulBitzChain.LevelPlan.nT : Nat := 2 * LP.t + 1

/-- Level `l`'s row count (`(lev l).Y`, independent of the state). -/
def YAt (l : Nat) : Nat := if l = 0 then 2 ^ LP.r0 * P.slots else LP.W * 2 ^ LP.eAt (l - 1)

/-- Forest `t`'s depth: `⌈log₂ Y_l⌉` for a left forest, `⌈log₂ W⌉` for a right one. -/
def dT (t : Nat) : Nat := if t % 2 = 0 then clog (P.YAt LP (t / 2)) else clog LP.W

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
def forests (z : Z C) : Trees C := ⟨P.nC LP, LP.nT, P.leafT seg φ LP g z, P.dT LP⟩

/-- The same batch with no leaves: its shape. -/
def forests0 : Trees C := ⟨P.nC LP, LP.nT, fun _ _ => one, P.dT LP⟩

/-- The deepest forest. -/
def DT : Nat := maxDepth (P.dT LP) (LP.nT)

/-- The terminal roots `g^(T_j)` (`1` past the terminal columns). -/
def tgt (z : Z C) (j : Nat) : C := if j < (P.levOf seg φ LP z LP.t).C then npow g (z.2.T j) else one

/-- Level `l`'s root difference over the columns: left root minus right root, terminal: left root
minus `g^(T_j)`. -/
def rd (z : Z C) (l : Nat) : Nat → C :=
  if l < LP.t then fun j => sub ((P.forests seg φ LP g z).root (2 * l) j) ((P.forests seg φ LP g z).root (2 * l + 1) j)
  else fun j => sub ((P.forests seg φ LP g z).root (2 * LP.t) j) (P.tgt seg φ LP g z j)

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
  P.side seg φ LP z && (List.range (LP.t + 1)).all fun l => allZero (P.rd seg φ LP g z l) (P.nC LP)

/-- Step 7's message (tag `4`): the sent root of every nonterminal level, as the claims of both
of its forests; the terminal forest's claim is `g^T`'s extension at `κ`, computed. -/
def rootState (o : Z C × List C) (msg : List C) : Option (Z C × BT C) :=
  some (o.1, (o.2, fun t => if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2,
    fun t => (o.2, if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2)))

/-- **The receiver of protocol v4.** -/
noncomputable def chainV4 (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    Red C Unit (Z C × BT C) :=
  ((((P.frontRed seg φ dec F).comp
    (Red.step 3 (P.auxCheck φ LP bits decAux) (P.frontOut seg φ))).comp
    (vzeroRed (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g z l) (P.side seg φ LP))).comp
    (Red.step 4 (P.rootState seg φ LP g)
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g o.1 l) o.2 = zero))))).comp
    (Red.param (batchTreeRed (P.forests0 (C := C) LP) 5 6 0 (P.DT LP)).N
      (batchTreeRed (P.forests0 (C := C) LP) 5 6 0 (P.DT LP)).deg (P.side seg φ LP)
      (fun z => batchTreeRed (P.forests seg φ LP g z) 5 6 0 (P.DT LP)))

/-- **The output claim**: the side claims (lengths, parities) and every forest's leaf claim. -/
def chainOut (o : Z C × BT C) : Bool :=
  P.side seg φ LP o.1 && (P.forests seg φ LP g o.1).inAt (0 + P.DT LP) o.2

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
    (P.forests seg φ LP g z).root t j = prodTo (fun i => P.leafT seg φ LP g z t (j + 2 ^ P.nC LP * i)) (2 ^ P.dT LP t) := by
  show lay _ (P.nC LP) (P.dT LP t) j = _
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
theorem root_left (z : Z C) (l j : Nat) (hj : j < (P.levOf seg φ LP z l).C) :
    (P.forests seg φ LP g z).root (2 * l) j
      = leafProd (fun y => (P.levOf seg φ LP z l).x y j) (fun y => npow g ((P.levOf seg φ LP z l).a y))
          (P.levOf seg φ LP z l).Y := by
  have hj' : j < 2 ^ P.nC LP := Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l)
  rw [P.root_eq seg φ LP g z _ j, leafProd_eq]
  have h2 : 2 * l % 2 = 0 := by omega
  have h3 : 2 * l / 2 = l := by omega
  have e : ∀ i, P.leafT seg φ LP g z (2 * l) (j + 2 ^ P.nC LP * i)
      = if i < (P.levOf seg φ LP z l).Y ∧ decide (j < (P.levOf seg φ LP z l).C) = true then
          sel ((P.levOf seg φ LP z l).x i j) (npow g ((P.levOf seg φ LP z l).a i)) else one := by
    intro i
    simp only [leafT, h2, h3, ite_true, lo_mod _ _ _ hj', lo_div _ _ _ hj', decide_eq_true_eq]
  rw [prodTo_congr _ (fun i _ => e i), prod_guard _ _ _ (by
    rw [lev_Y, dT, ite_eq_left h2, h3]; exact le_two_pow_clog _), ite_eq_left (decide_eq_true hj)]

omit [DecidableEq C] in
/-- **A right forest's root** at a column of its level: `g` to the committed expansion. -/
theorem root_right (z : Z C) (l j : Nat) (hj : j < (P.levOf seg φ LP z l).C) :
    (P.forests seg φ LP g z).root (2 * l + 1) j
      = leafProd (fun h => z.2.bits l h j) (fun h => npow g (2 ^ h)) LP.W := by
  have hj' : j < 2 ^ P.nC LP := Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l)
  rw [P.root_eq seg φ LP g z _ j, leafProd_eq]
  have h2 : ¬ (2 * l + 1) % 2 = 0 := by omega
  have h3 : (2 * l + 1) / 2 = l := by omega
  have e : ∀ i, P.leafT seg φ LP g z (2 * l + 1) (j + 2 ^ P.nC LP * i)
      = if i < LP.W ∧ decide (j < (P.levOf seg φ LP z l).C) = true then
          sel (z.2.bits l i j) (npow g (2 ^ i)) else one := by
    intro i
    simp only [leafT, h2, h3, ite_false, lo_mod _ _ _ hj', lo_div _ _ _ hj', decide_eq_true_eq]
  rw [prodTo_congr _ (fun i _ => e i), prod_guard _ _ _ (by
    rw [dT, ite_eq_right h2]; exact le_two_pow_clog _), ite_eq_left (decide_eq_true hj)]

/-! ## Step 6 -/

/-- **Step 6 is sound**: the terminal check, the side claims and every root difference vanishing
give the front's output claim (`aux_sound`). Hypotheses: `hb`, `h` by the generator's order
certificate; `hOK` by the plan's public check. -/
theorem auxStep_sound {bits : Nat} (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits)
    (decAux : List C → Aux) :
    (Red.step 3 (P.auxCheck φ LP bits decAux) (P.frontOut seg φ)).Sound (P.frontOut seg φ)
      (P.forestIn seg φ LP g) :=
  Red.step_sound 3 _ _ _ fun x msg z hc hout => by
    have hz : z.1 = x := by
      unfold auxCheck at hc; split at hc
      · cases hc; rfl
      · cases hc
    simp only [forestIn, side, parityOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hout
    obtain ⟨⟨hok, hpar, htpar⟩, hzero⟩ := hout
    have hroots : ∀ l, l < LP.t + 1 → ∀ j, j < 2 ^ P.nC LP → P.rd seg φ LP g z l j = zero := fun l hl =>
      (allZero_iff _ _).1 (hzero l hl)
    refine P.aux_sound seg φ LP hb h hOK decAux x msg z hc (hz ▸ hok) ?_ hpar ?_ htpar
    · intro l hl j hj
      have e := hroots l (by omega) j (Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z l))
      simp only [rd, ite_eq_left hl] at e
      rw [← P.root_left seg φ LP g z l j hj, ← P.root_right seg φ LP g z l j hj]
      exact eq_of_sub_eq_zero e
    · intro j hj
      have e := hroots LP.t (by omega) j (Nat.lt_of_lt_of_le hj (P.lev_C_le seg φ LP z LP.t))
      simp only [rd, Nat.lt_irrefl, ite_false] at e
      rw [← P.root_left seg φ LP g z LP.t j hj]
      have := eq_of_sub_eq_zero e
      rw [this, tgt, ite_eq_left hj]

/-! ## Step 7 -/

theorem rootStep_sound :
    (Red.step 4 (P.rootState seg φ LP g)
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g o.1 l) o.2 = zero)))).Sound
      (fun o => P.side seg φ LP o.1 && decide (o.2.length = P.nC LP)
        && (List.range (LP.t + 1)).all (fun l => decide (mle (P.rd seg φ LP g o.1 l) o.2 = zero)))
      (fun zb => P.side seg φ LP zb.1 && (P.forests seg φ LP g zb.1).inAt 0 zb.2) :=
  Red.step_sound 4 _ _ _ fun o msg zb hb hout => by
    cases hb
    simp only [Bool.and_eq_true] at hout
    obtain ⟨hside, hin⟩ := hout
    have hlen := ((P.forests seg φ LP g o.1).inAt_iff 0 _).1 hin
    have hr : ∀ t, t < LP.nT → (if t < 2 * LP.t then msg.getD (t / 2) zero else mle (P.tgt seg φ LP g o.1) o.2)
        = mle ((P.forests seg φ LP g o.1).root t) o.2 := fun t ht =>
      (P.forests seg φ LP g o.1).inAt_zero_root _ hin (fun _ => rfl) t ht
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

omit [DecidableEq C] in
theorem forests_eq (z : Z C) : P.forests seg φ LP g z = { P.forests0 (C := C) LP with L := P.leafT seg φ LP g z } := rfl

/-- **The receiver of protocol v4 is round-by-round sound**: from "every group's residual vanishes
on every row" to the side claims (lengths, parities) and every forest's leaf claim. Hypotheses:
`enumQ` enumerates `F_q` (`IntMulBitzLift.enumQ`); `hfib` bounds `φ`'s fibres
(`IntMulBitzLift.fib_phiQ320`, `F = 2^145` at `GF(2^320)`; `fib_phiQ192`, `F = 2^17` at `GF(2^192)`); `hb`, `h` by the challenge field's
generator certificate (`ChallengeField.bits_pos`, `generator_hasOrder`); `hOK` by the level plan's
public check (`Plan.LevelOK`, decidable). -/
theorem chainV4_sound (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) :
    (P.chainV4 seg φ LP g dec F bits decAux).Sound (P.frontIn seg) (P.chainOut seg φ LP g) := by
  have s1 := P.frontRed_sound seg φ dec F Dsig.Spine.IntMulBitzLift.enumQ
    Dsig.Spine.IntMulBitzLift.enumQ_nodup Dsig.Spine.IntMulBitzLift.mem_enumQ hfib
  have s2 := P.auxStep_sound seg φ LP g hb h hOK decAux
  have s3 := vzeroRed_sound (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g z l) (P.side seg φ LP)
  have s4 := P.rootStep_sound seg φ LP g
  have s5 := Red.param_sound (N := (batchTreeRed (P.forests0 (C := C) LP) 5 6 0 (P.DT LP)).N)
    (deg := (batchTreeRed (P.forests0 (C := C) LP) 5 6 0 (P.DT LP)).deg) (ok := P.side seg φ LP)
    (ρ := fun z => batchTreeRed (P.forests seg φ LP g z) 5 6 0 (P.DT LP))
    (inA := fun z => (P.forests seg φ LP g z).inAt 0) (outB := fun z => (P.forests seg φ LP g z).inAt (0 + P.DT LP))
    (fun z => by rw [forests_eq]; exact (batchTreeRed_shape _ _ 5 6 (P.DT LP) 0).1)
    (fun z => by rw [forests_eq]; exact (batchTreeRed_shape _ _ 5 6 (P.DT LP) 0).2)
    (fun z => batchTreeRed_sound _ 5 6 (P.DT LP) 0)
  exact Red.comp_sound (Red.comp_sound (Red.comp_sound (Red.comp_sound s1 s2) s3) s4) s5

/-- **The output claim read as leaf claims**: the side claims, and for every forest its leaf
claim (the leaf table's extension at the forest's own point equals its claimed value). -/
theorem chainOut_iff (o : Z C × BT C) :
    P.chainOut seg φ LP g o = true ↔ P.side seg φ LP o.1 = true ∧ o.2.1.length = P.nC LP + P.DT LP ∧
      ∀ t, t < LP.nT → treeIn (P.leafT seg φ LP g o.1 t) (P.nC LP + P.dT LP t) 0 (o.2.2.2 t) = true := by
  unfold chainOut
  rw [Bool.and_eq_true, Nat.zero_add, (P.forests seg φ LP g o.1).inAt_leaves (P.DT LP) o.2
    (fun t ht => le_maxDepth (P.dT LP) LP.nT t ht)]
  rfl

theorem chainV4_degSum (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    degSum (P.chainV4 seg φ LP g dec F bits decAux).deg 0 (P.chainV4 seg φ LP g dec F bits decAux).N
      = errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) (LP.nT) (P.DT LP) := by
  have hstep : ∀ {A B : Type} (k : Nat) (f : A → List C → Option B) (inA : A → Bool),
      degSum (Red.step (R := C) k f inA).deg 0 (Red.step (R := C) k f inA).N = 0 := fun _ _ _ => rfl
  have hvz : degSum (vzeroRed (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g z l) (P.side seg φ LP)).deg 0
      (vzeroRed (R := C) (P.nC LP) (LP.t + 1) (fun z l => P.rd seg φ LP g z l) (P.side seg φ LP)).N = P.nC LP := by
    show degSum (fun _ => 1) 0 (P.nC LP) = _
    rw [degSum_const _ 1 (P.nC LP) 0 (fun _ _ => rfl), Nat.mul_one]
  have htr := batchTreeRed_degSum (P.forests0 (C := C) LP) 5 6 (P.DT LP) 0
  rw [batchNum_eq] at htr
  simp only [chainV4, Red.comp_degSum, Red.param_degSum, P.frontRed_degSum, hstep, hvz, htr]
  unfold errorNumeratorV4 forests0
  simp only [Nat.add_zero]

/-- **The multiplier's v4 soundness, counted.** For every plan whose rows fit (`hP`, the shape
check of `IntMulCo::new`) and whose shapes' sides stay below `q` (`hq`), every level plan passing
its public check (`hOK`), every committed segment on which some row of some group is not exact,
every decoding of the messages, every prover strategy `Pr` and every duplicate-free list `S` of
challenges: the challenge tuples on which the receiver accepts with true output claims (lengths,
parities, leaf claims) number at most `errorNumeratorV4 · |S|^N / |S|`. Hypotheses: `hfib`, `hb`,
`h` as in `chainV4_sound`; `hP`, `hq`, `hOK` decidable for a concrete plan. -/
theorem chainV4_count (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List C) (hS : S.Nodup) (Pr : Strat C) :
    ((tuples S (P.chainV4 seg φ LP g dec F bits decAux).N).filter
        ((P.chainV4 seg φ LP g dec F bits decAux).accepts (P.chainOut seg φ LP g) Pr ())).length * S.length
      ≤ errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) (LP.nT) (P.DT LP)
          * S.length ^ (P.chainV4 seg φ LP g dec F bits decAux).N := by
  have hc := Red.count (P.chainV4_sound seg φ LP g dec F decAux hfib hb h hOK) S hS Pr ()
    (P.front_input_false seg hP hq hbad)
  rwa [P.chainV4_degSum] at hc

theorem chainV4_N (dec : List C → List Q) (F bits : Nat) (decAux : List C → Aux) :
    1 ≤ (P.chainV4 seg φ LP g dec F bits decAux).N := by
  simp only [chainV4, frontRed, Red.comp_N]
  show 1 ≤ _ + _ + _ + _ + 1 + _ + _ + _ + _
  omega

/-- **The multiplier's v4 soundness**, as a fraction of the `|S|^N` challenge tuples: at most
`errorNumeratorV4 · |S|^(N - 1)` of them make the receiver accept with true output claims.
Hypotheses as for `chainV4_count`. -/
theorem chainV4_count' (dec : List C → List Q) (F : Nat) (decAux : List C → Aux) {bits : Nat}
    (hfib : ∀ S : List C, S.Nodup → ∀ B : List Q, (S.filter (fun r => B.contains (φ r))).length ≤ F * B.length)
    (hb : 0 < bits) (h : HasOrder g (order bits)) (hOK : P.LevelOK LP bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List C) (hS : S.Nodup) (Pr : Strat C) :
    ((tuples S (P.chainV4 seg φ LP g dec F bits decAux).N).filter
        ((P.chainV4 seg φ LP g dec F bits decAux).accepts (P.chainOut seg φ LP g) Pr ())).length
      ≤ errorNumeratorV4 F P.n P.bq P.Mseg (P.nC LP) (LP.nT) (P.DT LP)
          * S.length ^ ((P.chainV4 seg φ LP g dec F bits decAux).N - 1) := by
  have hc := P.chainV4_count seg φ LP g dec F decAux hfib hb h hOK hP hq hbad S hS Pr
  obtain ⟨N', hN'⟩ : ∃ N', (P.chainV4 seg φ LP g dec F bits decAux).N = N' + 1 :=
    ⟨(P.chainV4 seg φ LP g dec F bits decAux).N - 1, by
      have := P.chainV4_N seg φ LP g dec F bits decAux; omega⟩
  rw [hN'] at hc ⊢
  rw [Nat.add_sub_cancel]
  cases S with
  | nil => simp [tuples]
  | cons a S' =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_right hc (by simp)

end Plan

open Dsig.BinField (bin320) in
/-- **The v4 multiplier at `GF(2^320)`**: `chainV4_count'` with the challenges read in `F_q` by
`phiQ` (the low 176 bits modulo `q`, at most `2^145` drawn values a residue,
`IntMulBitzLift.fib_phiQ320`) and the field's generator `1 + XY` of order `2^320 - 1`. Hypotheses:
`hOK`, `hP`, `hq` the plan's public checks (decidable). -/
theorem chainV4_count_bin320 (P : Plan) (seg : Nat → BitVec 64) (LP : LevelPlan)
    (dec : List bin320.E → List Q) (decAux : List bin320.E → Aux)
    (hOK : P.LevelOK LP bin320.bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List bin320.E) (hS : S.Nodup) (Pr : Strat bin320.E) :
    ((tuples S (P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator dec (2 ^ 145) bin320.bits decAux).N).filter
        ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator dec (2 ^ 145) bin320.bits decAux).accepts
          (P.chainOut seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator) Pr ())).length
      ≤ errorNumeratorV4 (2 ^ 145) P.n P.bq P.Mseg (P.nC LP) (LP.nT) (P.DT LP)
          * S.length ^ ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin320.generator dec (2 ^ 145)
              bin320.bits decAux).N - 1) :=
  P.chainV4_count' seg _ LP _ dec (2 ^ 145) decAux Dsig.Spine.IntMulBitzLift.fib_phiQ320 bin320.bits_pos
    bin320.generator_hasOrder hOK hP hq hbad S hS Pr

open Dsig.BinField (bin192) in
/-- **The v4 multiplier at `GF(2^192)`**: `chainV4_count'` with the challenges read in `F_q` by
`phiQ` (the low 176 bits modulo `q`, at most `2^17` drawn values a residue,
`IntMulBitzLift.fib_phiQ192`) and the field's generator `X^3 + Z` of order `2^192 - 1`. Hypotheses:
`hOK`, `hP`, `hq` the plan's public checks (decidable). -/
theorem chainV4_count_bin192 (P : Plan) (seg : Nat → BitVec 64) (LP : LevelPlan)
    (dec : List bin192.E → List Q) (decAux : List bin192.E → Aux)
    (hOK : P.LevelOK LP bin192.bits) (hP : P.OK) (hq : P.FitsQ)
    (hbad : ∃ gr, gr < P.G ∧ ∃ x, x < (P.grp gr).count ∧
      prodsVal seg ((P.grp gr).row x).prods ≠ linsVal seg ((P.grp gr).row x).lins)
    (S : List bin192.E) (hS : S.Nodup) (Pr : Strat bin192.E) :
    ((tuples S (P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator dec (2 ^ 17) bin192.bits decAux).N).filter
        ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator dec (2 ^ 17) bin192.bits decAux).accepts
          (P.chainOut seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator) Pr ())).length
      ≤ errorNumeratorV4 (2 ^ 17) P.n P.bq P.Mseg (P.nC LP) LP.nT (P.DT LP)
          * S.length ^ ((P.chainV4 seg Dsig.Spine.IntMulBitzLift.phiQ LP bin192.generator dec (2 ^ 17)
              bin192.bits decAux).N - 1) :=
  P.chainV4_count' seg _ LP _ dec (2 ^ 17) decAux Dsig.Spine.IntMulBitzLift.fib_phiQ192 bin192.bits_pos
    bin192.generator_hasOrder hOK hP hq hbad S hS Pr

/-! ## A plan that passes the checks

One group of four `64 × 64 → 128` product rows on a `2^12` row cube (`256` slots a row) with the
WORD level plan of the design: trees of `2^12` leaves (`r0 = 4`), `W = 192`, one nonterminal level
handing on `4` column bits, at `GF(2^192)`. -/

/-- A `64 × 64 → 128` product row group of four rows on a `2^12` row cube. -/
def wordPlan : Plan := ⟨12, 1, 3, [⟨4, [(1, 64, 64)], [(1, 128)], fun _ _ _ => 0⟩]⟩

/-- Its level plan: `r0 = 4`, `W = 192`, `es = [4]`. -/
def wordLevels : Dsig.Spine.IntMulBitzChain.LevelPlan := ⟨4, 192, [4]⟩

example : wordPlan.LevelOK wordLevels 192 ∧ wordPlan.FitsQ ∧ wordPlan.OK := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Plan.LevelOK; decide
  · unfold Plan.FitsQ; decide
  · unfold Plan.OK Shape.OK; decide

end Dsig.Spine.IntMulSound

#assert_std_axioms Dsig.Spine.IntMulSound.Plan.chainV4_sound Dsig.Spine.IntMulSound.Plan.chainV4_degSum
  Dsig.Spine.IntMulSound.Plan.chainV4_count Dsig.Spine.IntMulSound.Plan.chainV4_count'
  Dsig.Spine.IntMulSound.Plan.chainOut_iff Dsig.Spine.IntMulSound.Plan.auxStep_sound
  Dsig.Spine.IntMulSound.Plan.rootStep_sound Dsig.Spine.IntMulSound.chainV4_count_bin320
  Dsig.Spine.IntMulSound.chainV4_count_bin192
  Dsig.Spine.IntMulSound.batchTreeRed_shape
