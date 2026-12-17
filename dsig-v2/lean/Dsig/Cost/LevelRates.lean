import Dsig.Cost.Hiding

/-!
# Pricing a rate that decreases per fold level

BinPcs folds one codeword at one rate: every stage's tree commits the folded codeword, and one
query set is checked through every stage. A rate per level (Flock's and WHIR's shape) commits the
first codeword at a high rate, cheap to encode, and re-encodes each folded polynomial at a lower
rate, which each stage then queries with its own, smaller, query set. That is a different
protocol and a different soundness accounting, which this development does not have. This module
prices it under a stated proxy, for a decision on whether to design it:

* stage `j` of `w_j` word variables at rate `2^-r_j` is charged the query count of a BinPcs opening
  that starts there (`sizeRow (6 + w_j) target r_j (folds.drop j) final pow`): the accounting of
  the stage's code and of the folds after it, the closest stated accounting to a per-level one;
* its bytes are its distinct fibers (stage 0: `2^f_0` base symbols; later: `2^f_j` extension
  symbols, nothing elided, since the query sets differ), its Octopus siblings, its root and one
  out-of-domain answer, at expected counts;
* encoding is charged per committed data bit at `encodePs r = 187 + 252 * 2^r` picoseconds (the
  line through `arxfloor`'s 2.2 ns at rate `1/8` and 0.69 ns at rate `1/2`, persvati Zen 5, 2^30
  bits), a later stage re-encoding `320 * 2^w_j` bits of extension coefficients; the rest of the
  opening at `1820 + 60 * 2^r` picoseconds per data bit (`arxfloor`: 2.3 ns at rate `1/8`, of which
  the stage-0 code folds, 0.48, scale with the code).

The single-rate rows are priced by the same encode and opening prices, with BinPcs's shared queries
(`Opening.expectedBytes`).
-/

namespace Dsig.Cost.LevelRates

open Dsig.Cost Dsig.ConcreteSecurity.BinPcsPlan

def encodePs (r : Nat) : Nat := 187 + 252 * 2 ^ r
def openPs (r : Nat) : Nat := 1820 + 60 * 2 ^ r

/-- A per-level plan: the shipped row's folds and final size, a rate per stage. -/
structure LevelPlan where
  n : Nat
  target : Target
  folds : List Nat
  final : Nat
  pow : Nat
  rates : List Nat
  deriving Repr

/-- A priced plan: query count per stage, expected bytes, encode and opening seconds, and the
hiding data bits at the first stage's queries (first fold `f_0`, 16 uniform rows). -/
structure Priced where
  queries : List Nat
  bytes : Float
  encodeS : Float
  openS : Float
  hidingDataBits : Nat
  deriving Repr

def wordsAt (p : LevelPlan) (j : Nat) : Nat := (p.n - 6) - (p.folds.take j).sum

def stageQueries (p : LevelPlan) (j : Nat) : Option Nat :=
  (sizeRow (6 + wordsAt p j) p.target (p.rates.getD j 3) (p.folds.drop j) p.final p.pow).map (·.queries)

def hidingBits (n f0 q : Nat) : Nat :=
  let plan : HidingPlan := ⟨⟨⟨n, .classical128, 3, [f0], 0, 0, 0, 0, 0, q⟩, .merged, .full⟩, 16⟩
  64 * plan.dataWords

def price (p : LevelPlan) : Option Priced := do
  let qs ← (List.range p.folds.length).mapM (stageQueries p)
  let stage := fun (j : Nat) =>
    let w := wordsAt p j
    let r := p.rates.getD j 3
    let f := p.folds.getD j 0
    let h := w + r - f
    let q := (qs.getD j 0).toFloat
    let sym := if j = 0 then baseBytes else extBytes
    expectedDistinct (2 ^ h) q * (2 ^ f * sym).toFloat + expectedSiblings h q * digestBytes.toFloat
      + (if j = 0 then 0 else (digestBytes + extBytes).toFloat)
  let fixed := (countBytes * (7 + 3 * p.folds.length) + 64 * extBytes
    + 2 * (2 * (p.n - 6) - p.final) * extBytes + (2 ^ p.final + 1) * extBytes + 8).toFloat
  let bytes := fixed + ((List.range p.folds.length).map stage).foldl (· + ·) 0
  let r0 := p.rates.getD 0 3
  let enc := (encodePs r0 * 2 ^ p.n).toFloat
    + ((List.range p.folds.length).drop 1).foldl (fun acc j =>
        acc + (encodePs (p.rates.getD j 3) * 320 * 2 ^ wordsAt p j).toFloat) 0
  return { queries := qs, bytes, encodeS := enc / 1.0e12,
           openS := (openPs r0 * 2 ^ p.n).toFloat / 1.0e12,
           hidingDataBits := hidingBits p.n (p.folds.headD 0) (qs.headD 0) }

/-- The single-rate opening at rate `2^-r` with the row's folds: BinPcs's shared queries. -/
def single (n : Nat) (target : Target) (folds : List Nat) (final pow r : Nat) : Option Priced := do
  let row ← sizeRow n target r folds final pow
  let o : Opening := ⟨row, .merged, .full⟩
  return { queries := [row.queries], bytes := (o.expectedBytes 1).total,
           encodeS := (encodePs r * 2 ^ n).toFloat / 1.0e12, openS := (openPs r * 2 ^ n).toFloat / 1.0e12,
           hidingDataBits := hidingBits n (folds.headD 0) row.queries }

/-! ## The table for a decision

`IO.println (table [26, 27, 28, 29, 30])`: per size, the shipped Classical128 row's folds, final
size and grinding at single rates 1/2, 1/4, 1/8 and at four per-level schedules. -/

def fmt (label : String) (p : Option Priced) : String := match p with
  | none => s!"  {label}: none"
  | some p => s!"  {label}: q={p.queries} bytes={(p.bytes/1000).round}K encode={(p.encodeS*1000).round}ms open={(p.openS*1000).round}ms hidingData={p.hidingDataBits / 1000000}M"
def oneSize (n : Nat) : String :=
  match Dsig.Cost.shippedRow n .classical128 with
  | none => ""
  | some r =>
    let L := fun (rates : List Nat) => price ⟨n, .classical128, r.folds, r.finalVars, r.powBits, rates⟩
    let k := r.folds.length
    s!"n={n} folds={r.folds} final={r.finalVars} pow={r.powBits} shipped rate=1/{2^r.logInvRate}\n" ++ "\n".intercalate [
      fmt "single 1/2" (single n .classical128 r.folds r.finalVars r.powBits 1),
      fmt "single 1/4" (single n .classical128 r.folds r.finalVars r.powBits 2),
      fmt "single 1/8" (single n .classical128 r.folds r.finalVars r.powBits 3),
      fmt "1/2 then 1/8" (L (1 :: List.replicate (k-1) 3)),
      fmt "1/2 then 1/32" (L (1 :: List.replicate (k-1) 5)),
      fmt "1/2,1/8,1/32,.." (L ((List.range k).map fun j => min 9 (1 + 2*j))),
      fmt "1/4 then 1/16" (L (2 :: List.replicate (k-1) 4))]

def table (ns : List Nat) : String := "\n".intercalate (ns.map oneSize)

end Dsig.Cost.LevelRates
