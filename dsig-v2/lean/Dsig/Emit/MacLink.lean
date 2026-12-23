import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase
import Dsig.Ir.LogUpBridge

/-! # `Dsig.Emit.MacLink`: 768 bits of an `F_p` proof tied to another proof by a MAC

Two proofs over different fields read the same hidden bits. Each commits them, the verifier draws
MAC challenges after both commitments, and each proof checks the revealed MACs on its own copy
(Frigo and shelat, ePrint 2024/2010, with the key's multiplier public). The bits are six 128-bit blocks
`X_0 .. X_5`; a user with fewer leaves the rest zero. Per repetition `r` the verifier
draws six challenges `a_{r,j} ∈ GF(2^128) = GF(2)[Z] / (g)`, `g = Z^128 + Z^7 + Z^2 + Z + 1`,
after both proofs committed a 128-bit mask `b_r`; the prover reveals
`m_r = Σ_j a_{r,j} X_j + b_r`. This file is the `F_p` side: one table that holds the bits once and
checks every `m_r` by an eval check (`Dsig.Ir.EvalCheck`), so no product is committed.
`Dsig.Emit.MlDsa65Linked` hides the message of an ML-DSA-65 signature with it.

## The identity

Read polynomials over `ℤ` with `0/1` coefficients: `A_{r,j}(Z)`, `X_j(Z)` (degree below `128`),
`B_r`, `M_r` (the mask and the revealed MAC, degree below `128`). Over `GF(2)` the product
`Σ_j A_{r,j} X_j + B_r` (degree at most `254`) is `M_r + g T_r` for the quotient `T_r` (degree at
most `126`), so over `ℤ` the difference is even:

    Σ_j A_{r,j}(Z) X_j(Z) + B_r(Z) - M_r(Z) - g(Z) T_r(Z) - 2 Q_r(Z) = 0         (mac_r)

with `Q_r` of degree below `256` and coefficients in `[-3, 384]` (coefficient `n` of the product
is at most `768`, of `g T_r` at most `5`). Conversely, if bits `A, X, B, M, T` and integers `Q` in
`[-3, 508]` satisfy `(mac_r)` in `F_p[Z]`, every coefficient is below `p` in absolute value, so it
holds in `ℤ[Z]`, so modulo `2` (`parity_of_coeff`): over `GF(2)`,
`Σ_j A_{r,j} X_j + B_r = M_r + g T_r`. Reduction modulo `g` (`red`, `GF(2)`-linear, sending `Z^k c`
to `mulX^k c` and `g` to `0`) turns that into `M_r = Σ_j a_{r,j} X_j + b_r` in `GF(2^128)`, with
the product `gfMul` that `mac.rs` computes (`mac_of_parity`).

**`link_sound`** (`link_sound_r1`, `link_sound_r3` for the emitted descriptors): for every witness
of `SatEval (linkDescriptor reps)` whose second-phase public columns hold the bits of challenges
`A r j` and revealed MACs `M r`, the mask cells are bits, the limbs are bytes, and
`M r = mac (A r) (limbBlock w) (maskOf w r)`: the MAC of the six blocks the limbs spell, under the
mask the column `b` holds. That the mask was committed before the challenges, and the
probability that a different key passes (`mac_change_one` in `panzk`), are the protocol's, not
this statement's.

## The table `link` (`2^10` rows)

| column | kind | rows | holds |
| --- | --- | --- | --- |
| `x` | committed, bit | `k < 768` | shared bit `k` (block `k / 128`, bit `k % 128`) |
| `b` | committed, bit | `128 r + i` | bit `i` of mask `b_r` |
| `limb` | committed | `l < 96` | byte `l` of the bits, little-endian |
| `t` | committed, second phase, bit | `128 r + i` | bit `i` of `T_r` |
| `q` | committed, second phase | `256 r + n` | `Q_r[n] + 3`, range-pulled from `rng` |
| `a{r}` | public, second phase | `128 j + i` | bit `i` of `a_{r,j}` |
| `m` | public, second phase | `128 r + i` | bit `i` of the revealed `m_r` |

and preprocessed columns: `e128 = row % 128`, `e256 = row % 256`, `bk{j} = [row / 128 = j]`,
`qb{r} = [row / 256 = r]`, `pw = 2^(row % 8)` on rows below `768`, `e8 = row / 8`, `lw = [row < 96]`.
`rng` (`2^9` rows) has `v = row` and the second-phase multiplicity `mult` of the pull `q_range`.

Eval checks: `pack` (`Σ_k 2^(k % 8) x_k Y^(k / 8) = Σ_l limb_l Y^l`, which ties the limbs to the
bits) and `mac{r}` for each repetition, `(mac_r)` as `6 + 1 + 5 + 1` terms: `a{r} · x` per block,
`b - m`, the five shifts of `t` (`g`'s exponents `0, 1, 2, 7, 128`), and `-2 (q - 3)`.
-/

namespace Dsig.Emit.MacLink

open Dsig.Piop Dsig.Ir

set_option autoImplicit false

/-! ## 1. The descriptor -/

/-- `1` for `true`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Rows of `link`. -/
def linkRows : Nat := 1 <<< 10

/-- Rows of `rng`, the range of `q`. -/
def rngRows : Nat := 1 <<< 9

/-- The exponents of `g = Z^128 + Z^7 + Z^2 + Z + 1`. -/
def gExps : List Nat := [0, 1, 2, 7, 128]

/-- A preprocessed column of `link` with row `i` holding `f i`. -/
def pre (name : String) (f : Nat → Nat) : EmitColumn :=
  .preprocessedValues name ((List.range linkRows).map f)

def aCol (r : Nat) : String := s!"a{r}"
def bkCol (j : Nat) : String := s!"bk{j}"
def qbCol (r : Nat) : String := s!"qb{r}"

def bkF (j : Nat) (i : Nat) : Nat := b2n (i / 128 == j)
def qbF (r : Nat) (i : Nat) : Nat := b2n (i / 256 == r)
def pwF (i : Nat) : Nat := if i < 768 then 2 ^ (i % 8) else 0
def lwF (i : Nat) : Nat := b2n (i < 96)

/-- `link` with `reps` repetitions. -/
def linkTable (reps : Nat) : EmitTable :=
  { name := "link", logRows := 10,
    columns := [.committed "x", .committed "b", .committed "limb", .committed "t", .committed "q"] ++
      (List.range reps).map (fun r => .pubCol (aCol r)) ++
      [.pubCol "m", pre "e128" (· % 128), pre "e256" (· % 256), pre "pw" pwF, pre "e8" (· / 8),
        pre "lw" lwF] ++
      (List.range 6).map (fun j => pre (bkCol j) (bkF j)) ++
      (List.range reps).map (fun r => pre (qbCol r) (qbF r)) }

def rngTable : EmitTable :=
  { name := "rng", logRows := 9, columns := [.preprocessedIndex "v", .committed "mult"] }

/-- Every `q` is a row of `rng`. -/
def qRange : EmitLogUpPull where
  name := "q_range"
  source := "link"
  target := "rng"
  selector := .const 1
  multiplicity := "mult"
  sourceTuple := [.col "q"]
  targetTuple := [.col "v"]

/-- `Σ_rows weight · value · X^exponent` over `link`. -/
def lpoly (weight exponent : String) (value : EmitExpr) : EmitEvalPoly :=
  { table := "link", weight := weight, exponent := exponent, value := value }

/-- `Σ_k 2^(k % 8) x_k Y^(k / 8) - Σ_l limb_l Y^l`. -/
def packCheck : EmitEvalCheck :=
  { name := "pack",
    terms := [
      { coeff := 1, shift := 0, factor := none, poly := lpoly "pw" "e8" (.col "x") },
      { coeff := p61 - 1, shift := 0, factor := none, poly := lpoly "lw" "e128" (.col "limb") }] }

/-- `(mac_r)`: `Σ_j A_{r,j} X_j + (B_r - M_r) - g T_r - 2 (q_r - 3)`. -/
def macCheck (r : Nat) : EmitEvalCheck :=
  { name := s!"mac{r}",
    terms :=
      (List.range 6).map (fun j =>
        { coeff := 1, shift := 0,
          factor := some (lpoly (bkCol j) "e128" (.col (aCol r))),
          poly := lpoly (bkCol j) "e128" (.col "x") }) ++
      [{ coeff := 1, shift := 0, factor := none,
          poly := lpoly (bkCol r) "e128" (.sub (.col "b") (.col "m")) }] ++
      gExps.map (fun s =>
        { coeff := p61 - 1, shift := s, factor := none, poly := lpoly (bkCol r) "e128" (.col "t") }) ++
      [{ coeff := p61 - 2, shift := 0, factor := none,
          poly := lpoly (qbCol r) "e256" (.sub (.col "q") (.const 3)) }] }

/-- The second phase: everything that depends on the challenges. -/
def linkSecondPhase (reps : Nat) : SecondPhase :=
  ⟨"mac", [("link", "t"), ("link", "q")] ++ (List.range reps).map (fun r => ("link", aCol r)) ++
    [("link", "m"), ("rng", "mult")]⟩

/-- **The link descriptor** with `reps` repetitions (`1 ≤ reps ≤ 3`). -/
def linkDescriptor (reps : Nat) : CanonicalDescriptor :=
  { tables := [linkTable reps, rngTable]
    polyGates := [mkBoolGate "x_bool" "link" "x", mkBoolGate "b_bool" "link" "b",
      mkBoolGate "t_bool" "link" "t"]
    logupPulls := [qRange]
    linmemBuses := [], beforeBounds := [], keccakCalls := []
    evalChecks := packCheck :: (List.range reps).map macCheck
    secondPhase := some (linkSecondPhase reps) }

#guard (validateDescriptor (linkDescriptor 1)).isOk
#guard (validateEvalChecks (linkDescriptor 1)).isOk
#guard (validateSecondPhase (linkDescriptor 1)).isOk
#guard (validateDescriptor (linkDescriptor 3)).isOk
#guard (validateEvalChecks (linkDescriptor 3)).isOk
#guard (validateSecondPhase (linkDescriptor 3)).isOk

/-! ## 2. `GF(2^128)` as `mac.rs` computes it, and reduction modulo `g` -/

/-- `Σ_{i<n} f i` under XOR. -/
def xorSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => xorSum n f ^^^ f n

/-- `Σ_{i<n} f i` under `xor` of booleans. -/
def xorB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorB n f ^^ f n

/-- `a · Z` in `GF(2^128)` (`mul_x`): shift, drop bit 128, add `Z^7 + Z^2 + Z + 1` if it was set. -/
def mulX (a : Nat) : Nat := ((a <<< 1) % 2 ^ 128) ^^^ (if a.testBit 127 then 0x87 else 0)

/-- `Z^k · a`. -/
def mulXn : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => mulX (mulXn k a)

theorem mulXn_succ (k a : Nat) : mulXn (k + 1) a = mulX (mulXn k a) := rfl

theorem mulXn_add (j k a : Nat) : mulXn (j + k) a = mulXn j (mulXn k a) := by
  induction j with
  | zero => simp [mulXn]
  | succ j ih => rw [Nat.add_right_comm, mulXn_succ, ih, mulXn_succ]

/-- The product in `GF(2^128)` (`mul`): `Σ_{i : b_i} Z^i a`. -/
def gfMul (a b : Nat) : Nat := xorSum 128 fun i => if b.testBit i then mulXn (i) a else 0

/-- Reduction modulo `g` of a polynomial of degree below `256`: `Σ_{i : n_i} Z^i`. -/
def red (n : Nat) : Nat := xorSum 256 fun i => if n.testBit i then mulXn (i) 1 else 0

/-- The carryless product `A(Z) X(Z)`: `Σ_{k : X_k} Z^k A`. -/
def clmul (a x : Nat) : Nat := xorSum 128 fun k => if x.testBit k then a <<< k else 0

/-- Exponent `s` of `g` (`gExps`). -/
def gE (s : Nat) : Nat := gExps.getD s 0

/-- `g(Z) T(Z)`. -/
def gMul (t : Nat) : Nat := xorSum 5 fun s => t <<< gE s

/-! ### Sums -/

theorem xorSum_xor (n : Nat) (f g : Nat → Nat) :
    xorSum n (fun i => f i ^^^ g i) = xorSum n f ^^^ xorSum n g := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih =>
    simp only [xorSum, ih]
    rw [Nat.xor_assoc, Nat.xor_assoc, ← Nat.xor_assoc (f n), Nat.xor_comm (f n) (xorSum n g),
      Nat.xor_assoc]

theorem xorSum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    xorSum n f = xorSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorSum_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) : xorSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorSum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem xorSum_add (m n : Nat) (f : Nat → Nat) :
    xorSum (m + n) f = xorSum m f ^^^ xorSum n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [xorSum]
  | succ n ih => rw [← Nat.add_assoc, xorSum, ih, xorSum, Nat.xor_assoc]

theorem xorSum_comm (m n : Nat) (f : Nat → Nat → Nat) :
    xorSum m (fun i => xorSum n (f i)) = xorSum n (fun k => xorSum m (fun i => f i k)) := by
  induction m with
  | zero => simp only [xorSum]; exact (xorSum_zero n _ (fun _ _ => rfl)).symm
  | succ m ih => simp only [xorSum]; rw [ih, ← xorSum_xor]

theorem testBit_xorSum (n : Nat) (f : Nat → Nat) (k : Nat) :
    (xorSum n f).testBit k = xorB n (fun i => (f i).testBit k) := by
  induction n with
  | zero => simp [xorSum, xorB]
  | succ n ih => simp only [xorSum, xorB, Nat.testBit_xor, ih]

theorem xorB_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) : xorB n f = xorB n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorB]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorB_false (n : Nat) (f : Nat → Bool) (h : ∀ i, i < n → f i = false) : xorB n f = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorB]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem xorB_add (m n : Nat) (f : Nat → Bool) :
    xorB (m + n) f = (xorB m f ^^ xorB n (fun i => f (m + i))) := by
  induction n with
  | zero => simp [xorB]
  | succ n ih => rw [← Nat.add_assoc, xorB, ih, xorB, Bool.xor_assoc]

/-- A sum that is zero outside `[0, m)` stops at `m`. -/
theorem xorB_trunc (m n : Nat) (f : Nat → Bool) (h : ∀ i, m ≤ i → f i = false) (hmn : m ≤ n) :
    xorB n f = xorB m f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [xorB_add, xorB_false k _ (fun i _ => h (m + i) (by omega)), Bool.xor_false]

theorem xorB_single (n r : Nat) (f : Nat → Bool) (hr : r < n) (h : ∀ i, i < n → i ≠ r → f i = false) :
    xorB n f = f r := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorB]
    by_cases hn : r = n
    · subst hn; rw [xorB_false r f (fun i hi => h i (by omega) (by omega)), Bool.false_xor]
    · rw [ih (by omega) (fun i hi hne => h i (by omega) hne), h n (by omega) (fun e => hn e.symm),
        Bool.xor_false]

theorem xorB_peel (n : Nat) (f : Nat → Bool) : xorB (n + 1) f = (f 0 ^^ xorB n (fun i => f (i + 1))) := by
  rw [Nat.add_comm, xorB_add]; simp [xorB, Nat.add_comm]

/-- **Reversal.** -/
theorem xorB_rev (n : Nat) (f : Nat → Bool) : xorB (n + 1) f = xorB (n + 1) (fun i => f (n - i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [xorB_peel (n + 1) f, ih (fun i => f (i + 1))]
    conv => rhs; rw [xorB]
    have e : xorB (n + 1) (fun i => f (n - i + 1)) = xorB (n + 1) (fun i => f (n + 1 - i)) :=
      xorB_congr (fun i hi => by rw [show n + 1 - i = n - i + 1 by omega])
    rw [e, Nat.sub_self, Bool.xor_comm]

/-! ### `mulX` is linear -/

theorem testBit_mulX (a k : Nat) :
    (mulX a).testBit k = ((decide (k < 128) && (decide (1 ≤ k) && a.testBit (k - 1))) ^^
      (a.testBit 127 && (0x87 : Nat).testBit k)) := by
  unfold mulX
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  cases a.testBit 127 <;> simp

theorem mulX_xor (a b : Nat) : mulX (a ^^^ b) = mulX a ^^^ mulX b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_mulX, testBit_mulX, testBit_mulX, Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit 127 <;> cases b.testBit 127 <;> cases a.testBit (k - 1) <;> cases b.testBit (k - 1) <;>
    cases decide (k < 128) <;> cases decide (1 ≤ k) <;> cases (0x87 : Nat).testBit k <;> rfl

theorem mulX_zero : mulX 0 = 0 := rfl

theorem iter_mulX_xor (k a b : Nat) : mulXn (k) (a ^^^ b) = mulXn (k) a ^^^ mulXn (k) b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => rw [mulXn_succ, ih, mulX_xor, mulXn_succ, mulXn_succ]

theorem iter_mulX_zero (k : Nat) : mulXn (k) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulXn_succ, ih, mulX_zero]

theorem iter_mulX_xorSum (k n : Nat) (f : Nat → Nat) :
    mulXn (k) (xorSum n f) = xorSum n (fun i => mulXn (k) (f i)) := by
  induction n with
  | zero => exact iter_mulX_zero k
  | succ n ih => simp only [xorSum]; rw [iter_mulX_xor, ih]

theorem iter_mulX_ite (k : Nat) (c : Bool) (v : Nat) :
    mulXn (k) (if c then v else 0) = if c then mulXn (k) v else 0 := by
  cases c <;> simp [iter_mulX_zero]

/-! ### Powers of `Z` below `128` -/

theorem mulX_pow (i : Nat) (hi : i < 127) : mulX (2 ^ i) = 2 ^ (i + 1) := by
  unfold mulX
  have h127 : (2 ^ i).testBit 127 = false := by
    rw [Nat.testBit_two_pow]; simp; omega
  rw [h127, Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  simp

theorem iter_mulX_one (i : Nat) (hi : i < 128) : mulXn (i) 1 = 2 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mulXn_succ, ih (by omega), mulX_pow i (by omega)]

/-- `Σ_{i<128} c_i 2^i = c`. -/
theorem xorSum_bits (c : Nat) (hc : c < 2 ^ 128) :
    xorSum 128 (fun i => if c.testBit i then 2 ^ i else 0) = c := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_xorSum]
  by_cases hk : k < 128
  · rw [xorB_single 128 k _ hk (fun i _ hne => by
      by_cases h : c.testBit i <;> simp [h, hne])]
    by_cases h : c.testBit k <;> simp [h]
  · rw [xorB_false 128 _ (fun i hi => by
      by_cases h : c.testBit i <;> simp [h, Nat.testBit_two_pow] <;> omega)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-! ### Reduction -/

theorem red_xor (a b : Nat) : red (a ^^^ b) = red a ^^^ red b := by
  unfold red
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem red_zero : red 0 = 0 := xorSum_zero _ _ (fun i _ => by simp)

theorem red_xorSum (n : Nat) (f : Nat → Nat) : red (xorSum n f) = xorSum n (fun i => red (f i)) := by
  induction n with
  | zero => exact red_zero
  | succ n ih => simp only [xorSum]; rw [red_xor, ih]

theorem red_ite (c : Bool) (v : Nat) : red (if c then v else 0) = if c then red v else 0 := by
  cases c <;> simp [red_zero]

/-- Below `Z^128`, reduction is the identity. -/
theorem red_low (c : Nat) (hc : c < 2 ^ 128) : red c = c := by
  unfold red
  rw [show 256 = 128 + 128 from rfl, xorSum_add]
  have hz : xorSum 128 (fun i => if c.testBit (128 + i) then mulXn (128 + i) 1 else 0) = 0 :=
    xorSum_zero _ _ (fun i _ => by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 128 i)))]
      rfl)
  rw [hz, Nat.xor_zero]
  conv => rhs; rw [← xorSum_bits c hc]
  exact xorSum_congr (fun i hi => by
    by_cases h : c.testBit i <;> simp [h, iter_mulX_one i hi])

theorem mulX_xorSum (n : Nat) (f : Nat → Nat) : mulX (xorSum n f) = xorSum n (fun i => mulX (f i)) :=
  iter_mulX_xorSum 1 n f

theorem mulX_ite (c : Bool) (v : Nat) : mulX (if c then v else 0) = if c then mulX v else 0 := by
  cases c <;> simp [mulX_zero]

/-- `red (Z a) = Z · red a` below degree `256`. -/
theorem red_shift1 (a : Nat) (ha : a < 2 ^ 255) : red (a <<< 1) = mulX (red a) := by
  have L : red (a <<< 1) = xorSum 255 (fun i => if a.testBit i then mulX (mulXn (i) 1) else 0) := by
    unfold red
    rw [show 256 = 1 + 255 from rfl, xorSum_add]
    have h0 : xorSum 1 (fun i => if (a <<< 1).testBit i then mulXn (i) 1 else 0) = 0 := by
      simp [xorSum]
    rw [h0, Nat.zero_xor]
    apply xorSum_congr
    intro i _
    rw [Nat.testBit_shiftLeft, show 1 + i = i + 1 by omega, mulXn_succ]
    simp
  have R : red a = xorSum 255 (fun i => if a.testBit i then mulXn (i) 1 else 0) := by
    unfold red
    rw [show 256 = 255 + 1 from rfl, xorSum, Nat.testBit_lt_two_pow ha]
    simp
  rw [L, R, mulX_xorSum]
  exact xorSum_congr (fun i _ => (mulX_ite _ _).symm)

/-- `red (Z^k a) = Z^k · red a` below degree `256`. -/
theorem red_shift (a k : Nat) (ha : a <<< k < 2 ^ 256) : red (a <<< k) = mulXn (k) (red a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : a <<< (k + 1) = (a <<< k) <<< 1 := by rw [Nat.shiftLeft_add]
    have hk : a <<< k < 2 ^ 255 := by
      rw [e, Nat.shiftLeft_eq, Nat.pow_one] at ha
      have : (2 : Nat) ^ 256 = 2 ^ 255 * 2 := by rw [Nat.pow_succ]
      omega
    rw [e, red_shift1 _ hk, ih (Nat.lt_trans hk (by decide)), mulXn_succ]

/-- **The product.** For `a, x < 2^128`, reducing the carryless product is `gfMul`. -/
theorem red_clmul (a x : Nat) (ha : a < 2 ^ 128) : red (clmul a x) = gfMul a x := by
  unfold clmul gfMul
  rw [red_xorSum]
  apply xorSum_congr
  intro k hk
  rw [red_ite, red_shift a k (by
      rw [Nat.shiftLeft_eq]
      calc a * 2 ^ k < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le ha
            (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.two_pow_pos 128)
        _ = 2 ^ 256 := by rw [← Nat.pow_add]),
    red_low a ha]

/-- `Z^128 = Z^7 + Z^2 + Z + 1`: `g` reduces to `0`. -/
theorem iter_mulX_128 : mulXn (128) 1 = 0x87 := by
  rw [show 128 = 1 + 127 from rfl, mulXn_add, iter_mulX_one 127 (by omega)]
  rfl

/-- `Σ_s Z^(gE s) c` for `c`. -/
def gRed (c : Nat) : Nat := xorSum 5 fun s => mulXn (gE s) c

theorem gRed_xor (a b : Nat) : gRed (a ^^^ b) = gRed a ^^^ gRed b := by
  unfold gRed; rw [← xorSum_xor]; exact xorSum_congr (fun s _ => iter_mulX_xor _ _ _)

theorem gRed_one : gRed 1 = 0 := by
  unfold gRed
  simp only [xorSum, gE, gExps, List.getD_cons_succ, List.getD_cons_zero, iter_mulX_128]
  rfl

theorem gRed_pow (i : Nat) (hi : i < 128) : gRed (2 ^ i) = 0 := by
  rw [← iter_mulX_one i hi]
  unfold gRed
  have : ∀ s, mulXn (gE s) (mulXn (i) 1) = mulXn (i) (mulXn (gE s) 1) := fun s => by
    rw [← mulXn_add, ← mulXn_add, Nat.add_comm]
  rw [xorSum_congr (fun s _ => this s), ← iter_mulX_xorSum]
  exact (congrArg _ gRed_one).trans (iter_mulX_zero i)

theorem gRed_xorSum (n : Nat) (f : Nat → Nat) : gRed (xorSum n f) = xorSum n (fun i => gRed (f i)) := by
  induction n with
  | zero => unfold gRed; exact xorSum_zero _ _ (fun s _ => iter_mulX_zero _)
  | succ n ih => simp only [xorSum]; rw [gRed_xor, ih]

/-- **`g T` reduces to `0`.** -/
theorem red_gMul (t : Nat) (ht : t < 2 ^ 128) : red (gMul t) = 0 := by
  unfold gMul
  rw [red_xorSum]
  have h : ∀ s, s < 5 → red (t <<< gE s) = mulXn (gE s) t := fun s hs => by
    have hg : gE s ≤ 128 := by
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with h | h | h | h | h <;> subst h <;> decide
    rw [red_shift t _ (by
        rw [Nat.shiftLeft_eq]
        calc t * 2 ^ gE s < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le ht
              (Nat.pow_le_pow_right (by omega) hg) (Nat.two_pow_pos 128)
          _ = 2 ^ 256 := by rw [← Nat.pow_add]),
      red_low t ht]
  rw [xorSum_congr h]
  show gRed t = 0
  rw [← xorSum_bits t ht, gRed_xorSum]
  exact xorSum_zero _ _ (fun i hi => by
    by_cases hb : t.testBit i
    · simp only [hb, ite_true]; exact gRed_pow i hi
    · simp only [hb]; unfold gRed; exact xorSum_zero _ _ (fun s _ => iter_mulX_zero _))



/-! ### The MAC -/

/-- `Σ_j a_j X_j + b` in `GF(2^128)` over six blocks: `mac.rs`'s `mac`. -/
def mac (a x : Nat → Nat) (b : Nat) : Nat := b ^^^ xorSum 6 fun j => gfMul (a j) (x j)

theorem testBit_clmul (a x n : Nat) (hx : x < 2 ^ 128) :
    (clmul a x).testBit n = xorB (n + 1) (fun e => a.testBit e && x.testBit (n - e)) := by
  unfold clmul
  rw [testBit_xorSum]
  conv => rhs; rw [xorB_rev n]
  let f : Nat → Bool := fun k => x.testBit k && (decide (k ≤ n) && a.testBit (n - k))
  have h1 : xorB 128 (fun k => (if x.testBit k then a <<< k else 0).testBit n) = xorB 128 f :=
    xorB_congr (fun k _ => by
      by_cases hk : x.testBit k <;> simp [f, hk, Nat.testBit_shiftLeft])
  have h2 : xorB (n + 1) (fun k => a.testBit (n - k) && x.testBit (n - (n - k))) = xorB (n + 1) f :=
    xorB_congr (fun k hk => by
      simp only [f, show n - (n - k) = k by omega, show k ≤ n from by omega, decide_true, Bool.true_and]
      exact Bool.and_comm _ _)
  have hz : ∀ k, min 128 (n + 1) ≤ k → f k = false := fun k hk => by
    simp only [f]
    by_cases h : 128 ≤ k
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))]; rfl
    · have : n < k := by omega
      simp [show ¬ k ≤ n by omega]
  rw [h1, h2, xorB_trunc _ 128 f hz (Nat.min_le_left _ _), xorB_trunc _ (n + 1) f hz (Nat.min_le_right _ _)]

theorem testBit_gMul (t n : Nat) :
    (gMul t).testBit n = xorB 5 (fun s => decide (gE s ≤ n) && t.testBit (n - gE s)) := by
  unfold gMul
  rw [testBit_xorSum]
  exact xorB_congr (fun s _ => by rw [Nat.testBit_shiftLeft])

/-- **From parities to the MAC.** If, at every coefficient `n`, the parities of
`Σ_j A_j X_j`, `B`, `M` and `g T` add to zero, then `M` is the MAC `Σ_j a_j X_j + b`. -/
theorem mac_of_parity (a x : Nat → Nat) (b m t : Nat)
    (ha : ∀ j, j < 6 → a j < 2 ^ 128) (hx : ∀ j, j < 6 → x j < 2 ^ 128)
    (hb : b < 2 ^ 128) (hm : m < 2 ^ 128) (ht : t < 2 ^ 128)
    (h : ∀ n, (xorB 6 (fun j => xorB (n + 1) (fun e => (a j).testBit e && (x j).testBit (n - e))) ^^
      b.testBit n ^^ m.testBit n ^^ xorB 5 (fun s => decide (gE s ≤ n) && t.testBit (n - gE s))) = false) :
    m = mac a x b := by
  have hLR : xorSum 6 (fun j => clmul (a j) (x j)) ^^^ b = m ^^^ gMul t := by
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_xor, Nat.testBit_xor, testBit_xorSum, testBit_gMul,
      xorB_congr (fun j hj => testBit_clmul (a j) (x j) n (hx j hj))]
    have := h n
    revert this
    generalize xorB 6 _ = p
    generalize xorB 5 _ = q
    cases p <;> cases q <;> cases b.testBit n <;> cases m.testBit n <;> decide
  have := congrArg red hLR
  rw [red_xor, red_xor, red_xorSum, red_gMul t ht, red_low b hb, red_low m hm, Nat.xor_zero,
    xorSum_congr (fun j hj => red_clmul (a j) (x j) (ha j hj))] at this
  rw [← this, mac, Nat.xor_comm]

/-- The first repetition of `tests/p256_link.rs`'s known answer (RFC 6979 A.2.5 key and digest,
challenges from the link bytes `kat link`, mask `0x0123..6677`), whose value an implementation
that shares no code with this one computed. -/
def katA : Nat → Nat := fun j => [0x5d16b003ed958394f23200573b62745d, 0x3466fcf4e611a0ae19916a786e0783ef,
  0x9bc6f13082e0fe2049f45848c7495a25, 0x8db8f83854afb203a035601419e0b5c2,
  0x6ab5af8bd0fa0b1c38fc459a1d0fdeee, 0x374863236b659558c007912cd947cdc5].getD j 0

def katX : Nat → Nat := fun j => [0xc049b8923b61fa6ce669622e60f29fb6, 0x60fed4ba255a9d31c961eb74c6356d68,
  0xf2f1b20c2d7e9f5177a3c294d4462299, 0x7903fe1008b8bc99a41ae9e95628bc64,
  0x1a831d0268e9891562113d8a62add1bf, 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc7].getD j 0

#guard mac katA katX 0x0123456789abcdef0011223344556677 = 0x77d55bfe871280e1c7b50ba3099856e7
#guard mac katA katX 0x0123456789abcdef0011223344556677 ≠ mac katA (fun j => katX j ^^^ (if j = 2 then 1 else 0)) 0x0123456789abcdef0011223344556677

/-! ### Numbers from bits -/

/-- `Σ_{i<K} 2^i f_i`. -/
def bitsVal : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | K + 1, f => 2 ^ K * (f K).toNat + bitsVal K f

theorem bitsVal_lt (K : Nat) (f : Nat → Bool) : bitsVal K f < 2 ^ K := by
  induction K with
  | zero => simp [bitsVal]
  | succ K ih =>
    simp only [bitsVal, Nat.pow_succ]
    cases f K <;> simp <;> omega

theorem testBit_bitsVal (K : Nat) (f : Nat → Bool) (j : Nat) :
    (bitsVal K f).testBit j = (decide (j < K) && f j) := by
  induction K with
  | zero => simp [bitsVal]
  | succ K ih =>
    simp only [bitsVal]
    rw [Nat.testBit_two_pow_mul_add _ (bitsVal_lt K f)]
    by_cases hj : j < K
    · simp [hj, ih, show j < K + 1 by omega]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj)]
      by_cases hjK : j = K
      · subst hjK; cases f j <;> simp
      · have : 0 < j - K := by omega
        cases f K <;> simp [show ¬ j < K + 1 by omega] <;>
          exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr (by omega))

theorem bitsVal_add (m n : Nat) (f : Nat → Bool) :
    bitsVal (m + n) f = bitsVal m f + 2 ^ m * bitsVal n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
    rw [← Nat.add_assoc, bitsVal, ih, bitsVal, Nat.pow_add, Nat.mul_add, Nat.mul_assoc]
    omega

/-- `Σ_{l<L} 256^l v_l`. -/
def bytesVal : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | L + 1, v => bytesVal L v + 256 ^ L * v L

/-- Bytes made of bits make the number of the bits. -/
theorem bytesVal_bits (L : Nat) (f : Nat → Bool) (v : Nat → Nat)
    (hv : ∀ l, l < L → v l = bitsVal 8 (fun i => f (8 * l + i))) :
    bytesVal L v = bitsVal (8 * L) f := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [bytesVal, ih (fun l hl => hv l (by omega)), show 8 * (L + 1) = 8 * L + 8 by omega, bitsVal_add,
      hv L (by omega), show (256 : Nat) ^ L = 2 ^ (8 * L) by rw [Nat.pow_mul]]


/-! ## 3. Integers and their parities -/

/-- `Σ_{i<n} f i` over `Int`. -/
def sumZ : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumZ n f + f n

theorem sumZ_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : sumZ n f = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- A sum of bits whose terms vanish from `K` on lies in `[0, K]`. -/
theorem sumZ_bits_bound (K : Nat) (f : Nat → Int) (h01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hK : ∀ i, K ≤ i → f i = 0) :
    ∀ n, 0 ≤ sumZ n f ∧ sumZ n f ≤ min n K
  | 0 => by simp [sumZ]
  | n + 1 => by
    have ih := sumZ_bits_bound K f h01 hK n
    simp only [sumZ]
    by_cases hn : K ≤ n
    · rw [hK n hn]; omega
    · have := h01 n; omega

/-- The parity of a sum of bits is their XOR. -/
theorem sumZ_bool_emod (n : Nat) (f : Nat → Bool) :
    sumZ n (fun i => ((f i).toNat : Int)) % 2 = ((xorB n f).toNat : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumZ, xorB]
    rw [Int.add_emod, ih]
    cases xorB n f <;> cases f n <;> decide

theorem sumZ_emod (n : Nat) (f : Nat → Int) : sumZ n f % 2 = sumZ n (fun i => f i % 2) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ]; rw [Int.add_emod, ih, Int.add_emod (sumZ n _), Int.emod_emod_of_dvd _ (by decide)]

/-- **One coefficient, modulo `2`.** If the products, the mask, the MAC, the shifts of `T` and an
even term add to zero over `ℤ` (with the signs of `(mac_r)`), their parities XOR to `false`. -/
theorem parity_of_coeff (P : Nat → Int) (p : Nat → Bool) (b m : Bool) (ts : Nat → Bool) (Q : Int)
    (hP : ∀ j, j < 6 → P j % 2 = ((p j).toNat : Int))
    (h : sumZ 6 P + ((b.toNat : Int) - (m.toNat : Int)) - sumZ 5 (fun s => ((ts s).toNat : Int)) - 2 * Q = 0) :
    (xorB 6 p ^^ b ^^ m ^^ xorB 5 ts) = false := by
  have h6 : sumZ 6 P % 2 = ((xorB 6 p).toNat : Int) := by
    rw [sumZ_emod, sumZ_congr (fun j hj => hP j hj), sumZ_bool_emod]
  have h5 := sumZ_bool_emod 5 ts
  have e : (sumZ 6 P + (b.toNat : Int) + (m.toNat : Int) + sumZ 5 (fun s => ((ts s).toNat : Int))) % 2 = 0 := by
    have : sumZ 6 P + (b.toNat : Int) + (m.toNat : Int) + sumZ 5 (fun s => ((ts s).toNat : Int)) =
        2 * (Q + (m.toNat : Int) + sumZ 5 (fun s => ((ts s).toNat : Int))) := by omega
    rw [this]; simp
  rw [Int.add_emod, Int.add_emod (sumZ 6 P + _), Int.add_emod (sumZ 6 P), h6, h5] at e
  revert e
  generalize xorB 6 p = x
  generalize xorB 5 ts = y
  cases x <;> cases y <;> cases b <;> cases m <;> decide

/-! ## 4. Reading the descriptor -/

open Dsig.Ir.IntReflect

theorem sumF_congr {n : Nat} {f g : Nat → Fp61} (h : ∀ i, i < n → f i = g i) : sumF n f = sumF n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumF]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumF_ofInt (g : Nat → Int) : ∀ n, sumF n (fun i => ofInt (g i)) = ofInt (sumZ n g)
  | 0 => zero_eq_ofInt
  | n + 1 => by simp only [sumF, sumZ]; rw [sumF_ofInt g n, add_ofInt]

/-- A sum with one nonzero term is that term. -/
theorem sumF_single {f : Nat → Fp61} (r0 : Nat) : ∀ n, r0 < n →
    (∀ i, i < n → i ≠ r0 → f i = CommRingOps.zero) → sumF n f = f r0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, hr, h => by
    simp only [sumF]
    by_cases hn : r0 = n
    · subst hn
      rw [sumF_zero r0 f (fun i hi => h i (by omega) (by omega)), LawfulCommRing.zero_add]
    · rw [sumF_single r0 n (by omega) (fun i hi hne => h i (by omega) hne),
        h n (by omega) (fun e => hn e.symm), LawfulCommRing.add_zero]

theorem sumF_add (a : Nat) (f : Nat → Fp61) : ∀ b,
    sumF (a + b) f = CommRingOps.add (sumF a f) (sumF b (fun i => f (a + i)))
  | 0 => by simp only [Nat.add_zero, sumF]; rw [LawfulCommRing.add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, sumF, sumF_add a f b, sumF, LawfulCommRing.add_assoc]

/-- A sum that vanishes outside `[lo, lo + k)` is the sum over that window. -/
theorem sumF_window (f : Nat → Fp61) (lo k n : Nat) (hn : lo + k ≤ n)
    (h : ∀ i, i < n → (i < lo ∨ lo + k ≤ i) → f i = CommRingOps.zero) :
    sumF n f = sumF k (fun i => f (lo + i)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sumF_add, sumF_add, sumF_zero lo f (fun i hi => h i (by omega) (.inl hi)), LawfulCommRing.zero_add,
    sumF_zero c _ (fun i hi => h _ (by omega) (.inr (by omega))), LawfulCommRing.add_zero]

theorem ofInt_zero_mul (z : Int) : ofInt (0 * z) = CommRingOps.zero := by
  rw [Int.zero_mul, ← zero_eq_ofInt]

theorem ofNat_p61_sub (k : Nat) (hk : k ≤ p61) : Fp61.ofNat (p61 - k) = ofInt (-(k : Int)) := by
  rw [ofNat_eq_ofInt, ofInt_eq_iff]
  have : ((p61 - k : Nat) : Int) = -(k : Int) + (p61 : Int) := by omega
  rw [this, Int.add_emod_right]

section
variable (reps : Nat) (pub w : TableAssignment)

abbrev D : CanonicalDescriptor := linkDescriptor reps
abbrev L : EmitTable := linkTable reps

theorem find_link : (linkDescriptor reps).tables.find? (fun t => t.name == "link") = some (linkTable reps) := rfl
theorem find_rng : (linkDescriptor reps).tables.find? (fun t => t.name == "rng") = some rngTable := rfl

/-- The integer a column of `link` holds on a row. -/
abbrev zl (c : String) (r : Nat) : Int := rowZ (d := linkDescriptor reps) pub w (linkTable reps) r c

/-- The preprocessed and public columns of `link` that `reps` names. -/
structure LinkCols : Prop where
  e128 : (linkTable reps).columns.find? (fun c => c.name == "e128") = some (pre "e128" (· % 128))
  e256 : (linkTable reps).columns.find? (fun c => c.name == "e256") = some (pre "e256" (· % 256))
  pw : (linkTable reps).columns.find? (fun c => c.name == "pw") = some (pre "pw" pwF)
  e8 : (linkTable reps).columns.find? (fun c => c.name == "e8") = some (pre "e8" (· / 8))
  lw : (linkTable reps).columns.find? (fun c => c.name == "lw") = some (pre "lw" lwF)
  bk : ∀ j, j < 6 → (linkTable reps).columns.find? (fun c => c.name == bkCol j) = some (pre (bkCol j) (bkF j))
  qb : ∀ r, r < reps → (linkTable reps).columns.find? (fun c => c.name == qbCol r) = some (pre (qbCol r) (qbF r))
  a : ∀ r, r < reps → (linkTable reps).columns.find? (fun c => c.name == aCol r) = some (.pubCol (aCol r))
  m : (linkTable reps).columns.find? (fun c => c.name == "m") = some (.pubCol "m")

theorem linkCols_one : LinkCols 1 where
  e128 := rfl
  e256 := rfl
  pw := rfl
  e8 := rfl
  lw := rfl
  bk j hj := by
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
  qb r hr := by match r, hr with | 0, _ => rfl
  a r hr := by match r, hr with | 0, _ => rfl
  m := rfl

theorem linkCols_three : LinkCols 3 where
  e128 := rfl
  e256 := rfl
  pw := rfl
  e8 := rfl
  lw := rfl
  bk j hj := by
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
  qb r hr := by
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  a r hr := by
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  m := rfl

theorem pre_at {t : EmitTable} {c : String} {f : Nat → Nat}
    (h : t.columns.find? (fun x => x.name == c) = some (pre c f)) (r : Nat) (hr : r < linkRows) :
    evalEmitColAt (d := linkDescriptor reps) pub w t r c = Fp61.ofNat (f r) := by
  simp only [evalEmitColAt, h, pre]
  simp [hr]

/-- **Coefficient `e` of a polynomial over `link`** with preprocessed weight `fw` and exponent `fx`. -/
theorem lcoeff {wn en : String} {fw fx : Nat → Nat} (v : EmitExpr)
    (hw : (linkTable reps).columns.find? (fun c => c.name == wn) = some (pre wn fw))
    (hx : (linkTable reps).columns.find? (fun c => c.name == en) = some (pre en fx))
    (hfx : ∀ r, r < linkRows → fx r < p61) (e : Nat) :
    evalPolyCoeff (linkDescriptor reps) pub w (lpoly wn en v) e =
      sumF linkRows (fun r => if fx r = e then
        ofInt ((fw r : Int) * evalZ (rowZ (d := linkDescriptor reps) pub w (linkTable reps) r) v)
        else CommRingOps.zero) := by
  unfold evalPolyCoeff
  rw [show findTable (linkDescriptor reps) (lpoly wn en v).table = some (linkTable reps) from rfl]
  dsimp only
  apply sumF_congr
  intro r hr
  have hxr : evalRowExp (d := linkDescriptor reps) pub w (linkTable reps) (lpoly wn en v) r = fx r := by
    simp only [evalRowExp, lpoly]
    rw [pre_at reps pub w hx r hr]
    simp only [Fp61.ofNat, Nat.mod_eq_of_lt (hfx r hr)]
  rw [hxr]
  by_cases hfe : fx r = e
  · rw [ite_eq_left hfe, ite_eq_left hfe]
    unfold evalRowVal
    simp only [lpoly]
    rw [pre_at reps pub w hw r hr, evalEmitExpr_row, ofNat_eq_ofInt, mul_ofInt]
  · rw [ite_eq_right hfe, ite_eq_right hfe]

/-- Coefficient `e` of a block of `128` rows (`bk{j}`, `e128`). -/
theorem coeff_block (hc : LinkCols reps) (j : Nat) (hj : j < 6) (v : EmitExpr) (e : Nat) :
    evalPolyCoeff (linkDescriptor reps) pub w (lpoly (bkCol j) "e128" v) e =
      if e < 128 then ofInt (evalZ (rowZ (d := linkDescriptor reps) pub w (linkTable reps) (128 * j + e)) v)
      else CommRingOps.zero := by
  rw [lcoeff reps pub w v (hc.bk j hj) hc.e128 (fun r _ => Nat.lt_of_lt_of_le (Nat.mod_lt r (by decide)) (by decide)) e]
  by_cases he : e < 128
  · rw [ite_eq_left he, sumF_single (128 * j + e) linkRows (by unfold linkRows; simp; omega) (fun i _ hne => by
      by_cases hie : i % 128 = e
      · rw [ite_eq_left hie]
        have : bkF j i = 0 := by unfold bkF b2n; simp; omega
        rw [this]; exact ofInt_zero_mul _
      · rw [ite_eq_right hie])]
    rw [ite_eq_left (by omega), show bkF j (128 * j + e) = 1 by unfold bkF b2n; simp; omega]
    simp
  · rw [ite_eq_right he]
    exact sumF_zero _ _ (fun i _ => by rw [ite_eq_right (by have := Nat.mod_lt i (show 128 > 0 by decide); omega)])

/-- Coefficient `e` of a block of `256` rows (`qb{r}`, `e256`). -/
theorem coeff_qblock (hc : LinkCols reps) (r : Nat) (hr : r < reps) (hr4 : r < 4) (v : EmitExpr) (e : Nat) :
    evalPolyCoeff (linkDescriptor reps) pub w (lpoly (qbCol r) "e256" v) e =
      if e < 256 then ofInt (evalZ (rowZ (d := linkDescriptor reps) pub w (linkTable reps) (256 * r + e)) v)
      else CommRingOps.zero := by
  rw [lcoeff reps pub w v (hc.qb r hr) hc.e256 (fun i _ => Nat.lt_of_lt_of_le (Nat.mod_lt i (by decide)) (by decide)) e]
  by_cases he : e < 256
  · rw [ite_eq_left he, sumF_single (256 * r + e) linkRows (by unfold linkRows; simp; omega) (fun i _ hne => by
      by_cases hie : i % 256 = e
      · rw [ite_eq_left hie]
        have : qbF r i = 0 := by unfold qbF b2n; simp; omega
        rw [this]; exact ofInt_zero_mul _
      · rw [ite_eq_right hie])]
    rw [ite_eq_left (by omega), show qbF r (256 * r + e) = 1 by unfold qbF b2n; simp; omega]
    simp
  · rw [ite_eq_right he]
    exact sumF_zero _ _ (fun i _ => by rw [ite_eq_right (by have := Nat.mod_lt i (show 256 > 0 by decide); omega)])

theorem linkRows_lt (r : Nat) (hr : r < linkRows) : r < p61 :=
  Nat.lt_of_lt_of_le hr (by unfold linkRows p61; decide)

/-- Coefficient `l < 96` of `Σ_k 2^(k % 8) x_k Y^(k / 8)`. -/
theorem coeff_pack (hc : LinkCols reps) (l : Nat) (hl : l < 96) :
    evalPolyCoeff (linkDescriptor reps) pub w (lpoly "pw" "e8" (.col "x")) l =
      ofInt (sumZ 8 (fun i => (2 ^ i : Int) * zl reps pub w "x" (8 * l + i))) := by
  rw [lcoeff reps pub w _ hc.pw hc.e8 (fun r hr => Nat.lt_of_le_of_lt (Nat.div_le_self r 8) (linkRows_lt r hr)) l,
    sumF_window _ (8 * l) 8 linkRows (by unfold linkRows; simp; omega)
      (fun i _ hi => by rw [ite_eq_right (by omega)]),
    ← sumF_ofInt]
  apply sumF_congr
  intro i hi
  rw [ite_eq_left (by omega), show pwF (8 * l + i) = 2 ^ i by unfold pwF; rw [ite_eq_left (by omega)]; congr 1; omega]
  simp [IntReflect.evalZ, zl]

/-- Coefficient `l < 96` of `Σ_l limb_l Y^l`. -/
theorem coeff_limb (hc : LinkCols reps) (l : Nat) (hl : l < 96) :
    evalPolyCoeff (linkDescriptor reps) pub w (lpoly "lw" "e128" (.col "limb")) l = ofInt (zl reps pub w "limb" l) := by
  rw [lcoeff reps pub w _ hc.lw hc.e128 (fun r _ => Nat.lt_of_lt_of_le (Nat.mod_lt r (by decide)) (by decide)) l,
    sumF_single l linkRows (by unfold linkRows; simp; omega) (fun i _ hne => by
      by_cases hie : i % 128 = l
      · rw [ite_eq_left hie]
        have : lwF i = 0 := by unfold lwF b2n; simp; omega
        rw [this]; exact ofInt_zero_mul _
      · rw [ite_eq_right hie])]
  rw [ite_eq_left (by omega), show lwF l = 1 by unfold lwF b2n; simp; omega]
  simp [IntReflect.evalZ, zl]

/-! ### Terms -/

theorem termCoeff_none (tm : EmitEvalTerm) (hf : tm.factor = none) (n : Nat) :
    evalTermCoeff (linkDescriptor reps) pub w tm n =
      if n < tm.shift then CommRingOps.zero
      else CommRingOps.mul (Fp61.ofNat tm.coeff) (evalPolyCoeff (linkDescriptor reps) pub w tm.poly (n - tm.shift)) := by
  unfold evalTermCoeff
  by_cases hn : n < tm.shift
  · rw [ite_eq_left hn, ite_eq_left hn]
  · rw [ite_eq_right hn, ite_eq_right hn, hf]
    congr 1
    rw [sumF_single 0 _ (by omega) (fun i _ hi => by
      simp only [evalFactorCoeff, ite_eq_right hi]; exact LawfulCommRing.zero_mul _)]
    simp only [evalFactorCoeff, Nat.sub_zero]
    exact LawfulCommRing.one_mul _

theorem termCoeff_some (tm : EmitEvalTerm) (f : EmitEvalPoly) (hf : tm.factor = some f) (hs : tm.shift = 0) (n : Nat) :
    evalTermCoeff (linkDescriptor reps) pub w tm n =
      CommRingOps.mul (Fp61.ofNat tm.coeff) (sumF (n + 1) fun e =>
        CommRingOps.mul (evalPolyCoeff (linkDescriptor reps) pub w f e)
          (evalPolyCoeff (linkDescriptor reps) pub w tm.poly (n - e))) := by
  unfold evalTermCoeff
  rw [ite_eq_right (by omega), hf, hs]
  rfl

theorem foldr_ofInt {α : Type} (F : α → Fp61) (g : α → Int) :
    ∀ (l : List α), (∀ a ∈ l, F a = ofInt (g a)) →
      l.foldr (fun a acc => CommRingOps.add (F a) acc) CommRingOps.zero = ofInt ((l.map g).sum)
  | [], _ => zero_eq_ofInt
  | a :: l, h => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), foldr_ofInt F g l (fun b hb => h b (List.mem_cons_of_mem _ hb)), add_ofInt]

theorem sum_map_range (n : Nat) (g : Nat → Int) : ((List.range n).map g).sum = sumZ n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [sumZ]

end

/-! ### The checks as integer identities -/

section
variable (reps : Nat) (pub w : TableAssignment)

theorem foldrAdd_append (F : EmitEvalTerm → Fp61) (l1 l2 : List EmitEvalTerm) :
    (l1 ++ l2).foldr (fun a acc => CommRingOps.add (F a) acc) CommRingOps.zero =
      CommRingOps.add (l1.foldr (fun a acc => CommRingOps.add (F a) acc) CommRingOps.zero)
        (l2.foldr (fun a acc => CommRingOps.add (F a) acc) CommRingOps.zero) := by
  induction l1 with
  | nil => simp only [List.nil_append, List.foldr_nil]; rw [LawfulCommRing.zero_add]
  | cons a l ih => simp only [List.cons_append, List.foldr_cons]; rw [ih, LawfulCommRing.add_assoc]

theorem foldrAdd_map {β : Type} (F : EmitEvalTerm → Fp61) (mk : β → EmitEvalTerm) (l : List β) :
    (l.map mk).foldr (fun a acc => CommRingOps.add (F a) acc) CommRingOps.zero =
      l.foldr (fun b acc => CommRingOps.add (F (mk b)) acc) CommRingOps.zero := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.foldr_cons, ih]

theorem ite_ofInt_mul (c c' : Prop) [Decidable c] [Decidable c'] (a b : Int) :
    CommRingOps.mul (if c then ofInt a else CommRingOps.zero) (if c' then ofInt b else CommRingOps.zero) =
      ofInt ((if c then a else 0) * (if c' then b else 0)) := by
  by_cases h : c <;> by_cases h' : c' <;> simp [h, h', mul_ofInt, zero_eq_ofInt]

theorem ofNat_one_mul (x : Fp61) : CommRingOps.mul (Fp61.ofNat 1) x = x := LawfulCommRing.one_mul x

/-- Coefficient `n` of `A_{r,j} X_j` over `ℤ`. -/
def prodZ (r j n : Nat) : Int :=
  sumZ (n + 1) fun e => (if e < 128 then zl reps pub w (aCol r) (128 * j + e) else 0) *
    (if n - e < 128 then zl reps pub w "x" (128 * j + (n - e)) else 0)

/-- Coefficient `n` of `B_r - M_r`. -/
def bmZ (r n : Nat) : Int := if n < 128 then zl reps pub w "b" (128 * r + n) - zl reps pub w "m" (128 * r + n) else 0

/-- Coefficient `n` of `-Z^s T_r`. -/
def tZ (r n s : Nat) : Int := if n < s then 0 else -(if n - s < 128 then zl reps pub w "t" (128 * r + (n - s)) else 0)

/-- Coefficient `n` of `-2 Q_r`. -/
def qZ (r n : Nat) : Int := -2 * (if n < 256 then zl reps pub w "q" (256 * r + n) - 3 else 0)

theorem gExps_sum (g : Nat → Int) : (gExps.map g).sum = sumZ 5 (fun s => g (gE s)) := by
  simp [gExps, gE, sumZ, Int.add_assoc, Int.add_comm]

/-- **`(mac_r)` at coefficient `n`, in `F_p`.** -/
theorem macCoeff (hc : LinkCols reps) (r : Nat) (hr : r < reps) (hr4 : r < 4) (n : Nat) :
    evalCheckCoeff (linkDescriptor reps) pub w (macCheck r) n =
      ofInt (sumZ 6 (fun j => prodZ reps pub w r j n) + bmZ reps pub w r n +
        sumZ 5 (fun s => tZ reps pub w r n (gE s)) + qZ reps pub w r n) := by
  have hr6 : r < 6 := by omega
  unfold evalCheckCoeff macCheck
  simp only
  rw [foldrAdd_append, foldrAdd_append, foldrAdd_append, foldrAdd_map, foldrAdd_map]
  rw [foldr_ofInt _ (fun j => prodZ reps pub w r j n) (List.range 6) (fun j hj => by
      have hj6 := List.mem_range.mp hj
      rw [termCoeff_some reps pub w _ _ rfl rfl, ofNat_one_mul]
      unfold prodZ
      rw [← sumF_ofInt]
      apply sumF_congr
      intro e _
      simp only
      rw [coeff_block reps pub w hc j hj6, coeff_block reps pub w hc j hj6, ite_ofInt_mul]
      rfl),
    foldr_ofInt _ (fun s => tZ reps pub w r n s) gExps (fun s _ => by
      rw [termCoeff_none reps pub w _ rfl]
      unfold tZ
      by_cases hns : n < s
      · simp only [hns, ite_true]; exact zero_eq_ofInt
      · simp only [hns, ite_false]
        rw [coeff_block reps pub w hc r hr6, ofNat_p61_sub 1 (by decide)]
        by_cases h128 : n - s < 128
        · simp only [h128, ite_true]; rw [mul_ofInt]; congr 1; simp [IntReflect.evalZ, zl]
        · simp only [h128, ite_false]; rw [LawfulCommRing.mul_zero, Int.neg_zero, ← zero_eq_ofInt])]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [termCoeff_none reps pub w _ rfl, termCoeff_none reps pub w _ rfl]
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
  rw [coeff_block reps pub w hc r hr6, coeff_qblock reps pub w hc r hr hr4, ofNat_one_mul,
    ofNat_p61_sub 2 (by decide), sum_map_range, gExps_sum]
  unfold bmZ qZ
  by_cases h128 : n < 128 <;> by_cases h256 : n < 256 <;>
    simp [h128, h256, IntReflect.evalZ, zl, mul_ofInt, add_ofInt, zero_eq_ofInt]

end

/-! ## 5. The link is the MAC -/

section
variable (reps : Nat) (pub w : TableAssignment)

/-- Whether cell `k` of committed column `c` of `link` is `1`. -/
def bitAt (w : TableAssignment) (c : String) (k : Nat) : Bool := (w "link" c k).val == 1

/-- The mask `b_r` the column `b` holds: bits `128 r .. 128 r + 127`. -/
def maskOf (w : TableAssignment) (r : Nat) : Nat := bitsVal 128 fun i => bitAt w "b" (128 * r + i)

/-- Block `j` of the shared bits read from the limbs: `Σ_{l<16} 256^l limb_{16 j + l}`. -/
def limbBlock (w : TableAssignment) (j : Nat) : Nat := bytesVal 16 fun l => (w "link" "limb" (16 * j + l)).val

theorem toNat_mul_toNat (a b : Bool) : ((a.toNat : Int) * (b.toNat : Int)) = ((a && b).toNat : Int) := by
  cases a <;> cases b <;> rfl

theorem sumZ_bits_eq (K : Nat) (f : Nat → Bool) :
    sumZ K (fun i => (2 ^ i : Int) * ((f i).toNat : Int)) = (bitsVal K f : Int) := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [sumZ, bitsVal, ih]; push_cast; omega

theorem sumZ_bound (n : Nat) (f : Nat → Int) (lo hi : Int) (h : ∀ i, i < n → lo ≤ f i ∧ f i ≤ hi) :
    n * lo ≤ sumZ n f ∧ sumZ n f ≤ n * hi := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    have := ih (fun i hi' => h i (by omega)); have := h n (by omega)
    simp only [sumZ]; push_cast; constructor <;> (rw [Int.add_mul, Int.one_mul]; omega)

/-- The canonical value of a committed cell of `link`. -/
theorem zl_committed (c : String) (k : Nat)
    (hcol : (linkTable reps).columns.find? (fun x => x.name == c) = some (.committed c)) :
    zl reps pub w c k = ((w "link" c k).val : Int) := by
  simp only [zl, rowZ, evalEmitColAt, hcol]; rfl

theorem zl_public (c : String) (k : Nat)
    (hcol : (linkTable reps).columns.find? (fun x => x.name == c) = some (.pubCol c)) :
    zl reps pub w c k = ((pub "link" c k).val : Int) := by
  simp only [zl, rowZ, evalEmitColAt, hcol]; rfl

theorem decide_cast_eq (v : Nat) : decide ((v : Int) = 1) = (v == 1) := by
  by_cases h : v = 1
  · subst h; rfl
  · have : (v : Int) ≠ 1 := by omega
    simp [h, this]

theorem bool_of_zl (z : Int) (h : z = 0 ∨ z = 1) : z = ((decide (z = 1)).toNat : Int) := by
  rcases h with rfl | rfl <;> rfl

theorem val_ofNat_bool (b : Bool) : ((Fp61.ofNat b.toNat).val : Int) = (b.toNat : Int) := by
  cases b <;> rfl

theorem bit_gate (hs : Sat (linkDescriptor reps) pub w) (c : String) (g : String)
    (hg : mkBoolGate g "link" c ∈ (linkDescriptor reps).polyGates) (k : Nat) (hk : k < linkRows) :
    zl reps pub w c k = 0 ∨ zl reps pub w c k = 1 := by
  have := polyGate_rowZ (d := linkDescriptor reps) (g := mkBoolGate g "link" c) (find_link reps) (hs.1 _ hg) k hk
  exact bit_of_bool (rowZ_nonneg ..) (rowZ_lt ..) (by simpa [mkBoolGate, IntReflect.evalZ, IntReflect.evalZAdd,
    IntReflect.evalZMul] using this)

/-- Every `q` is below `512`. -/
theorem q_range (hs : Sat (linkDescriptor reps) pub w) (k : Nat) (hk : k < linkRows) :
    0 ≤ zl reps pub w "q" k ∧ zl reps pub w "q" k < 512 := by
  obtain ⟨j, hj, ht, _⟩ := logupPullSat_sound_row (d := linkDescriptor reps) (p := qRange)
    (find_link reps) (find_rng reps) (by show 1 <<< 10 < p61; unfold p61; decide) (hs.2.1 qRange (List.mem_singleton_self _)) k hk rfl
  simp only [evalEmitTuple, qRange, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht
  have hv : evalEmitExpr (evalEmitColAt (d := linkDescriptor reps) pub w rngTable j) (.col "v") = Fp61.ofNat j := rfl
  rw [hv] at ht
  have : zl reps pub w "q" k = (j : Int) := by
    simp only [zl, rowZ, evalEmitExpr] at ht ⊢
    rw [← ht]; simp only [Fp61.ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj (by unfold rngTable p61; decide))]
  rw [this]; exact ⟨Int.natCast_nonneg _, by unfold rngTable at hj; simp at hj; omega⟩

/-- **The limbs are the bits.** -/
theorem limb_bits (hc : LinkCols reps) (hs : SatEval (linkDescriptor reps) pub w) (l : Nat) (hl : l < 96) :
    (w "link" "limb" l).val = bitsVal 8 (fun i => bitAt w "x" (8 * l + i)) := by
  have hpack := hs.2 packCheck (List.mem_cons_self ..) l
  unfold evalCheckCoeff packCheck at hpack
  simp only [List.foldr_cons, List.foldr_nil] at hpack
  rw [termCoeff_none reps pub w _ rfl, termCoeff_none reps pub w _ rfl] at hpack
  simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero] at hpack
  rw [coeff_pack reps pub w hc l hl, coeff_limb reps pub w hc l hl, ofNat_one_mul, ofNat_p61_sub 1 (by decide),
    mul_ofInt, LawfulCommRing.add_zero, add_ofInt, zero_eq_ofInt, ofInt_eq_iff] at hpack
  have hx : ∀ i, i < 8 → zl reps pub w "x" (8 * l + i) = ((bitAt w "x" (8 * l + i)).toNat : Int) := fun i hi => by
    have hb := bit_gate reps pub w hs.1 "x" "x_bool" (List.mem_cons_self ..) (8 * l + i) (by unfold linkRows; simp; omega)
    rw [bool_of_zl _ hb, zl_committed reps pub w "x" _ rfl, decide_cast_eq]; rfl
  rw [sumZ_congr (fun i hi => by rw [hx i hi]), sumZ_bits_eq, zl_committed reps pub w "limb" _ rfl] at hpack
  have hlt := bitsVal_lt 8 (fun i => bitAt w "x" (8 * l + i))
  have hlim : (w "link" "limb" l).val < p61 := (w "link" "limb" l).isLt
  have := eq_zero_of_emod_eq_zero (a := (bitsVal 8 _ : Int) + -1 * ((w "link" "limb" l).val : Int)) hpack
    (by unfold p61 at hlim; omega) (by unfold p61 at hlim; omega)
  omega

end


section
variable (reps : Nat) (pub w : TableAssignment)

/-- Block `j` of the shared bits, as a number. -/
def xBlock (w : TableAssignment) (j : Nat) : Nat := bitsVal 128 fun k => bitAt w "x" (128 * j + k)

/-- The quotient `T_r` the column `t` holds. -/
def tOf (w : TableAssignment) (r : Nat) : Nat := bitsVal 128 fun i => bitAt w "t" (128 * r + i)

theorem sumZ_neg (n : Nat) (f : Nat → Int) : sumZ n (fun i => -(f i)) = -(sumZ n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumZ, ih]; omega

theorem zl_bit (hs : Sat (linkDescriptor reps) pub w) (c g : String)
    (hg : mkBoolGate g "link" c ∈ (linkDescriptor reps).polyGates)
    (hcol : (linkTable reps).columns.find? (fun x => x.name == c) = some (.committed c)) (k : Nat) (hk : k < linkRows) :
    zl reps pub w c k = ((bitAt w c k).toNat : Int) := by
  rw [bool_of_zl _ (bit_gate reps pub w hs c g hg k hk), zl_committed reps pub w c k hcol, decide_cast_eq]; rfl

theorem testBit_big (v : Nat) (hv : v < 2 ^ 128) (i : Nat) (hi : ¬ i < 128) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **One repetition: the revealed `M` is the MAC of the shared bits under the committed mask.** -/
theorem link_mac (hc : LinkCols reps) (hs : SatEval (linkDescriptor reps) pub w)
    (A : Nat → Nat) (M : Nat) (r : Nat) (hr : r < reps) (hr4 : r < 4)
    (hA : ∀ j, j < 6 → A j < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" (aCol r) (128 * j + i) = Fp61.ofNat ((A j).testBit i).toNat)
    (hM : M < 2 ^ 128 ∧ ∀ i, i < 128 → pub "link" "m" (128 * r + i) = Fp61.ofNat (M.testBit i).toNat) :
    M = mac A (xBlock w) (maskOf w r) := by
  apply mac_of_parity A (xBlock w) (maskOf w r) M (tOf w r) (fun j hj => (hA j hj).1)
    (fun j _ => bitsVal_lt _ _) (bitsVal_lt _ _) hM.1 (bitsVal_lt _ _)
  intro n
  have hcoef := hs.2 (macCheck r) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)) n
  rw [macCoeff reps pub w hc r hr hr4 n, zero_eq_ofInt, ofInt_eq_iff] at hcoef
  have hrow : ∀ j k, j < 8 → k < 128 → 128 * j + k < linkRows := fun j k hj hk => by unfold linkRows; simp; omega
  have hP : ∀ j, j < 6 → prodZ reps pub w r j n =
      sumZ (n + 1) (fun e => (((A j).testBit e && (xBlock w j).testBit (n - e)).toNat : Int)) := by
    intro j hj
    unfold prodZ
    apply sumZ_congr
    intro e _
    rw [← toNat_mul_toNat]
    congr 1
    · by_cases he : e < 128
      · rw [ite_eq_left he, zl_public reps pub w _ _ (hc.a r hr), (hA j hj).2 e he, val_ofNat_bool]
      · rw [ite_eq_right he, testBit_big _ (hA j hj).1 e he]; rfl
    · unfold xBlock
      rw [testBit_bitsVal]
      by_cases he : n - e < 128
      · rw [ite_eq_left he, zl_bit reps pub w hs.1 "x" "x_bool" (List.mem_cons_self ..) rfl _ (hrow j _ (by omega) he)]
        simp [he]
      · rw [ite_eq_right he]; simp [he]
  have hbm : bmZ reps pub w r n = (((maskOf w r).testBit n).toNat : Int) - ((M.testBit n).toNat : Int) := by
    unfold bmZ maskOf
    rw [testBit_bitsVal]
    by_cases hn : n < 128
    · rw [ite_eq_left hn, zl_bit reps pub w hs.1 "b" "b_bool" (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl _
        (hrow r n (by omega) hn), zl_public reps pub w _ _ hc.m, hM.2 n hn, val_ofNat_bool]
      simp [hn]
    · rw [ite_eq_right hn, testBit_big _ hM.1 n hn]; simp [hn]
  have ht : ∀ s, s < 5 → tZ reps pub w r n (gE s) =
      -(((decide (gE s ≤ n) && (tOf w r).testBit (n - gE s)).toNat : Int)) := by
    intro s _
    unfold tZ tOf
    rw [testBit_bitsVal]
    by_cases h1 : n < gE s
    · rw [ite_eq_left h1]; simp [show ¬ gE s ≤ n by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : n - gE s < 128
      · rw [ite_eq_left h2, zl_bit reps pub w hs.1 "t" "t_bool"
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl _ (hrow r _ (by omega) h2)]
        simp [h2, show gE s ≤ n by omega]
      · rw [ite_eq_right h2]; simp [h2]
  -- Bounds: the identity holds over the integers.
  have hPb : ∀ j, j < 6 → 0 ≤ prodZ reps pub w r j n ∧ prodZ reps pub w r j n ≤ 128 := by
    intro j hj
    rw [hP j hj]
    have := sumZ_bits_bound 128 (fun e => (((A j).testBit e && (xBlock w j).testBit (n - e)).toNat : Int))
      (fun e => by cases ((A j).testBit e && (xBlock w j).testBit (n - e)) <;> simp)
      (fun e he => by rw [testBit_big _ (hA j hj).1 e (by omega)]; rfl) (n + 1)
    omega
  have h6 := sumZ_bound 6 (fun j => prodZ reps pub w r j n) 0 128 hPb
  have h5 := sumZ_bound 5 (fun s => tZ reps pub w r n (gE s)) (-1) 0 (fun s hs5 => by
    rw [ht s hs5]; cases (decide (gE s ≤ n) && (tOf w r).testBit (n - gE s)) <;> simp)
  have hq : -1018 ≤ qZ reps pub w r n ∧ qZ reps pub w r n ≤ 6 := by
    unfold qZ
    by_cases hn : n < 256
    · rw [ite_eq_left hn]
      have := q_range reps pub w hs.1 (256 * r + n) (by unfold linkRows; simp; omega)
      omega
    · rw [ite_eq_right hn]; omega
  have hb1 : -1 ≤ bmZ reps pub w r n ∧ bmZ reps pub w r n ≤ 1 := by
    rw [hbm]; cases (maskOf w r).testBit n <;> cases M.testBit n <;> simp
  have hS := eq_zero_of_emod_eq_zero (by simpa using hcoef) (by omega) (by omega)
  rw [hbm, sumZ_congr ht, sumZ_neg] at hS
  apply parity_of_coeff (fun j => prodZ reps pub w r j n) _ _ _ _
    (if n < 256 then zl reps pub w "q" (256 * r + n) - 3 else 0)
    (fun j hj => by rw [hP j hj, sumZ_bool_emod])
  unfold qZ at hS
  omega

/-- **The link is the MAC (`(mac_r)` for every repetition).** For a witness of the link
descriptor whose second-phase public columns hold the bits of the challenges `A r j` and of the
revealed MACs `M r`: the mask cells are bits, the limbs are bytes, and each revealed `M r` is the
`GF(2^128)` MAC (`mac`, as `mac.rs` computes it) of the six 128-bit blocks the limbs spell, under
the committed mask `maskOf w r`. -/
theorem link_sound (hc : LinkCols reps) (hreps : reps ≤ 4) (hs : SatEval (linkDescriptor reps) pub w)
    (A : Nat → Nat → Nat) (M : Nat → Nat)
    (hA : ∀ r, r < reps → ∀ j, j < 6 → A r j < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" (aCol r) (128 * j + i) = Fp61.ofNat ((A r j).testBit i).toNat)
    (hM : ∀ r, r < reps → M r < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" "m" (128 * r + i) = Fp61.ofNat ((M r).testBit i).toNat) :
    (∀ r, r < reps → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1) ∧
    (∀ l, l < 96 → (w "link" "limb" l).val < 256) ∧
    ∀ r, r < reps → M r = mac (A r) (limbBlock w) (maskOf w r) := by
  refine ⟨fun r hr i hi => ?_, fun l hl => ?_, fun r hr => ?_⟩
  · have := bit_gate reps pub w hs.1 "b" "b_bool" (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (128 * r + i)
      (by unfold linkRows; simp; omega)
    rw [zl_committed reps pub w "b" _ rfl] at this
    omega
  · rw [limb_bits reps pub w hc hs l hl]; exact bitsVal_lt 8 _
  · have hj6 : ∀ j, j < 6 → limbBlock w j = xBlock w j := fun j hj =>
      bytesVal_bits 16 _ _ (fun l hl => by
        rw [limb_bits reps pub w hc hs (16 * j + l) (by omega)]
        exact congrArg (bitsVal 8) (funext fun i => by rw [show 8 * (16 * j + l) + i = 128 * j + (8 * l + i) by omega]))
    have hx : mac (A r) (limbBlock w) (maskOf w r) = mac (A r) (xBlock w) (maskOf w r) := by
      simp only [mac]
      rw [xorSum_congr (fun j hj => by rw [hj6 j hj])]
    rw [hx]
    exact link_mac reps pub w hc hs (A r) (M r) r hr (by omega) (hA r hr) (hM r hr)

end

/-- The conclusion of `link_sound` for `reps` repetitions. -/
def LinkMacs (reps : Nat) (pub w : TableAssignment) (A : Nat → Nat → Nat) (M : Nat → Nat) : Prop :=
  ((∀ r, r < reps → ∀ j, j < 6 → A r j < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" (aCol r) (128 * j + i) = Fp61.ofNat ((A r j).testBit i).toNat) →
    (∀ r, r < reps → M r < 2 ^ 128 ∧
      ∀ i, i < 128 → pub "link" "m" (128 * r + i) = Fp61.ofNat ((M r).testBit i).toNat) →
    (∀ r, r < reps → ∀ i, i < 128 → (w "link" "b" (128 * r + i)).val ≤ 1) ∧
    (∀ l, l < 96 → (w "link" "limb" l).val < 256) ∧
    ∀ r, r < reps → M r = mac (A r) (limbBlock w) (maskOf w r))

/-- `link_sound` for `p256_link_r1`. -/
theorem link_sound_r1 (pub w : TableAssignment) (hs : SatEval (linkDescriptor 1) pub w)
    (A : Nat → Nat → Nat) (M : Nat → Nat) : LinkMacs 1 pub w A M :=
  link_sound 1 pub w linkCols_one (by decide) hs A M

/-- `link_sound` for `p256_link_r3`. -/
theorem link_sound_r3 (pub w : TableAssignment) (hs : SatEval (linkDescriptor 3) pub w)
    (A : Nat → Nat → Nat) (M : Nat → Nat) : LinkMacs 3 pub w A M :=
  link_sound 3 pub w linkCols_three (by decide) hs A M


end Dsig.Emit.MacLink
