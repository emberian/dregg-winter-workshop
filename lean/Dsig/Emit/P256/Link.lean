import Dsig.Ir.EvalCheck
import Dsig.Ir.SecondPhase
import Dsig.Ir.LogUpBridge

/-! # `Dsig.Emit.P256.Link` — the MAC link of the zero-knowledge passkey, over `F_p`

The zero-knowledge passkey proves its binary half by VOLE-in-the-head and P-256 over `F_p`, and
links them with a MAC over the 768 bits both read: the key `x`, `y` and the digest `e`, each 256
bits least significant first, as six 128-bit blocks `X_0 .. X_5`. Per repetition `r` the verifier
draws six challenges `a_{r,j} ∈ GF(2^128) = GF(2)[Z] / (g)`, `g = Z^128 + Z^7 + Z^2 + Z + 1`,
after both proofs committed a 128-bit mask `b_r`; the prover reveals
`m_r = Σ_j a_{r,j} X_j + b_r`. This file is the `F_p` side: one table that holds the bits once and
checks every `m_r` by an eval check (`Dsig.Ir.EvalCheck`), so no product is committed.

## The identity

Read polynomials over `ℤ` with `0/1` coefficients: `A_{r,j}(Z)`, `X_j(Z)` (degree below `128`),
`B_r`, `M_r` (the mask and the revealed MAC, degree below `128`). Over `GF(2)` the product
`Σ_j A_{r,j} X_j + B_r` (degree at most `254`) is `M_r + g T_r` for the quotient `T_r` (degree at
most `126`), so over `ℤ` the difference is even:

    Σ_j A_{r,j}(Z) X_j(Z) + B_r(Z) - M_r(Z) - g(Z) T_r(Z) - 2 Q_r(Z) = 0         (mac_r)

with `Q_r` of degree below `256` and coefficients in `[-3, 384]` (coefficient `n` of the product
is at most `768`, of `g T_r` at most `5`). Conversely (`link_mac_sound`): if the bits `A, X, B, M,
T` and integers `Q` in a range far below `p` satisfy `(mac_r)` in `F_p[Z]`, it holds in `ℤ[Z]`,
so modulo `2` coefficient by coefficient, so `M_r = Σ_j A_{r,j} X_j + B_r mod g`: the MAC
`mac.rs` computes. The step from parities to `GF(2^128)` is `red`, reduction modulo `g`, which is
`GF(2)`-linear, sends `Z^k · c` to `mulX^k c` and kills `g`.

## The table `link` (`2^10` rows)

| column | kind | rows | holds |
| --- | --- | --- | --- |
| `x` | committed, bit | `k < 768` | shared bit `k` (block `k / 128`, bit `k % 128`) |
| `b` | committed, bit | `128 r + i` | bit `i` of mask `b_r` |
| `limb` | committed | `l < 96` | byte `l` of `x ‖ y ‖ e`, little-endian (the interface to P-256) |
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

namespace Dsig.Emit.P256.Link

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

/-- The emitted link descriptors: one and three repetitions. -/
def linkEmittedDescriptors : List (String × CanonicalDescriptor) :=
  [("p256_link_r1", linkDescriptor 1), ("p256_link_r3", linkDescriptor 3)]

end Dsig.Emit.P256.Link
