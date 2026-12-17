import Dsig.ConcreteSecurity.SemTurnPlan

/-!
# What an opening costs: its bytes, its query counts, and what a hiding plan leaves to data

The cost side of a `BinPcs` plan row (`Dsig.ConcreteSecurity.BinPcsPlan.Row`, whose security side
is `Row.meets`). An `Opening` is a row with the two wire choices that do not change its accounting:
the Merkle encoding (`OpeningEncoding`: merged Octopus paths, or one path per query below a
canopy) and the stage-0 fiber encoding (`FiberWire`: full, or reduced by the five symbols the final
polynomial fixes, single stage only, `crates/dsig-binfield/src/pcs_reduced.rs`).

* `Opening.bytes`: the bytes `BinPcsProof::to_bytes` writes (`crates/dsig-binfield/src/pcs.rs`),
  itemized, as a function of the claim count and the distinct fibers and Merkle siblings each
  stage opened. Exact over `Nat` (`Opening.exactBytes`), and the same expression at expected counts
  over `Float` (`Opening.expectedBytes`).
* `openedOfQueries`: the distinct fibers and siblings of each stage when the stage-0 fiber indices
  `sampled` are queried (`OpenedCounts::of_queries`).
* `expectedDistinct`, `expectedSiblings`: their means over uniform queries with replacement.
* `HidingPlan`: the table layout of the single hiding opening (`UniformPlan`, `pcs_uniform.rs`):
  `2^f0` rows of the first fold, the last `16` uniform, a pad block of `2^padBits` words at the
  front of every other row. `HidingPlan.dataWords` is what is left to the caller, and
  `HidingPlan.valid` what `UniformPlan::validate` and the SemVM schedule require of a plan: at least
  one data row past the uniform ones, a pad block shorter than a row, the general-position check's
  columns within a row (`UniformPlan::check_shape` at one claim), and five words of the pad block
  beyond the opened fibers (`Dsig.Crypto.UniformZkWholeProofHvzk`, `pad_null`).

The wire constants are those of `crates/dsig-binfield`: `COUNT_BYTES = 8`, `BIN_EXT_BYTES = 40`,
`BIN_DIGEST_BYTES = 48` (the proof system's digests; 32 at the `common128` target,
`Target.digestBytes`), an 8-byte `GF(2^64)` base symbol, and the
8-byte grinding nonce word written whether or not it is zero.
-/

namespace Dsig.Cost

open Dsig.ConcreteSecurity.BinPcsPlan

def countBytes : Nat := 8
def extBytes : Nat := 40
/-- The proof system's digest at every target but `common128` (`Target.digestBytes`). -/
def digestBytes : Nat := 48
def baseBytes : Nat := 8
/-- The base symbols of a stage-0 fiber the reduced wire leaves out: five `GF(2^64)` equations. -/
def reducedSymbols : Nat := 5

inductive Encoding
  | merged
  | canopy
  deriving DecidableEq, Repr

inductive FiberWire
  | full
  | reduced
  deriving DecidableEq, Repr

/-- A plan row with its wire choices. -/
structure Opening where
  row : Row
  encoding : Encoding := .merged
  wire : FiberWire := .full
  deriving Repr

/-- What one stage's query phase opened: distinct fibers and Merkle siblings. -/
structure Opened (α : Type) where
  fibers : α
  siblings : α
  deriving Repr

/-- The bytes of a proof, itemized as `BinPcsProof::to_bytes` writes them. -/
structure Bytes (α : Type) where
  framing : α
  laneEvals : α
  sumcheck : α
  innerRoots : α
  finalCoeffs : α
  fibers : List α
  siblings : List α
  powWord : α
  deriving Repr

def Bytes.total {α} [Add α] [OfNat α 0] (b : Bytes α) : α :=
  b.framing + b.laneEvals + b.sumcheck + b.innerRoots + b.finalCoeffs
    + b.fibers.foldl (· + ·) 0 + b.siblings.foldl (· + ·) 0 + b.powWord

namespace Opening

def wordVars (o : Opening) : Nat := o.row.bitVars - 6
def totalFolds (o : Opening) : Nat := o.wordVars - o.row.finalVars
def stages (o : Opening) : Nat := o.row.folds.length
def f0 (o : Opening) : Nat := o.row.folds.headD 0

/-- `log2` of each stage's leaf count: stage `i` commits `2^(d0 - f_0 - .. - f_i)` fibers
(`BinPcsParams::stage_leaf_bits`). -/
def stageLeafBits (o : Opening) : List Nat :=
  (o.row.folds.foldl (fun (acc : Nat × List Nat) k => (acc.1 - k, acc.2 ++ [acc.1 - k]))
    (o.wordVars + o.row.logInvRate, [])).2

/-- The canopy depth of a tree of height `h`: `min(h, ⌈log2 queries⌉)` (`canopy_depth`). -/
def canopyDepth (o : Opening) (h : Nat) : Nat :=
  min h (Nat.log2 (2 * o.row.queries - 1))

/-- The itemized bytes at given per-stage counts, over any arithmetic `α` with `c : Nat → α`.
Stage `0` sends `2^f_0` base symbols a fiber (less five under the reduced wire); stage `i > 0` sends
`2^f_i` extension symbols a fiber less one for each fiber of stage `i - 1`, which the verifier
folds. The canopy encoding adds a length word and `2^c` digests a stage. Extension symbols are
`ext` bytes (`extBytes`, the deployed `GF(2^320)`, unless named). -/
def bytesWith {α} [Add α] [Mul α] [Sub α] (c : Nat → α) (o : Opening) (claims : Nat)
    (opened : List (Opened α)) (digest : Nat := o.row.target.digestBytes) (ext : Nat := extBytes) :
    Bytes α :=
  let stages := o.stages
  let folds := o.row.folds
  let fiberBytes : List α :=
    (List.range stages).map fun i =>
      let fi := (opened.getD i ⟨c 0, c 0⟩).fibers
      let k := folds.getD i 0
      if i = 0 then
        match o.wire with
        | .full => fi * c (2 ^ k * baseBytes)
        | .reduced => fi * c ((2 ^ k - reducedSymbols) * baseBytes)
      else
        (fi * c (2 ^ k) - (opened.getD (i - 1) ⟨c 0, c 0⟩).fibers) * c ext
  let canopyWords := match o.encoding with
    | .merged => 0
    | .canopy => stages
  let canopyBytes : List Nat := match o.encoding with
    | .merged => o.stageLeafBits.map fun _ => 0
    | .canopy => o.stageLeafBits.map fun h => 2 ^ o.canopyDepth h * digest
  { framing := c (countBytes * (7 + 3 * stages + canopyWords))
    laneEvals := c (claims * 64 * ext)
    sumcheck := c ((2 * o.wordVars + 2 * o.totalFolds) * ext)
    innerRoots := c ((stages - 1) * digest)
    finalCoeffs := c ((2 ^ o.row.finalVars + 1) * ext)
    fibers := fiberBytes
    siblings := (List.range stages).map fun i =>
      (opened.getD i ⟨c 0, c 0⟩).siblings * c digest + c (canopyBytes.getD i 0)
    powWord := c 8 }

/-- The exact bytes of a proof that opened `opened` (`BinPcsParams::proof_bytes`). -/
def exactBytes (o : Opening) (claims : Nat) (opened : List (Opened Nat)) : Bytes Nat :=
  o.bytesWith id claims opened

/-- The bytes as an affine function of the per-stage counts, read off `bytesWith` over `Int` at
zero and at each unit count: `(constant, per-stage fiber coefficients, per-stage sibling
coefficients)`. A later stage's fiber leaves out one symbol per fiber of the stage before it, so a
fiber coefficient is negative-going by `40` for every stage but the last. -/
def linearBytes (o : Opening) (claims : Nat) : Int × List Int × List Int :=
  let zero : List (Opened Int) := (List.range o.stages).map fun _ => ⟨0, 0⟩
  let tot := fun (xs : List (Opened Int)) => (o.bytesWith Int.ofNat claims xs).total
  let k := tot zero
  let fib := (List.range o.stages).map fun i =>
    tot (zero.set i ⟨1, 0⟩) - k
  let sib := (List.range o.stages).map fun i =>
    tot (zero.set i ⟨0, 1⟩) - k
  (k, fib, sib)

end Opening

/-! ## The counts a query set opens -/

/-- One level of an Octopus multi-opening over sorted distinct indices: the siblings it sends (a
node whose sibling is not itself opened) and the parents. -/
def octopusLevel : List Nat → Nat × List Nat
  | a :: b :: rest =>
    if b = a ^^^ 1 then
      let (s, up) := octopusLevel rest
      (s, (a >>> 1) :: up)
    else
      let (s, up) := octopusLevel (b :: rest)
      (s + 1, (a >>> 1) :: up)
  | [a] => (1, [a >>> 1])
  | [] => (0, [])

/-- Sort and remove repeats. -/
def sortDedup (xs : List Nat) : List Nat :=
  ((xs.toArray.qsort (· < ·)).toList).eraseDups

/-- The siblings of a merged opening of the sorted distinct leaves `q` in a tree of height `h`. -/
def octopusSiblings (h : Nat) (q : List Nat) : Nat :=
  ((List.range h).foldl (fun (acc : Nat × List Nat) _ =>
    let (s, up) := octopusLevel acc.2
    (acc.1 + s, up.eraseDups)) (0, q)).1

/-- The counts of each stage when the stage-0 fiber indices `sampled` are queried
(`OpenedCounts::of_queries`): per stage the indices shift down by the stage's fold, repeats go,
and the Octopus opening sends its siblings; the canopy encoding sends every query's path below the
canopy. -/
def Opening.openedOfQueries (o : Opening) (sampled : List Nat) : List (Opened Nat) :=
  match o.encoding with
  | .canopy => o.stageLeafBits.map fun h =>
      ⟨sampled.length, sampled.length * (h - o.canopyDepth h)⟩
  | .merged =>
    let hs := o.stageLeafBits
    ((List.range hs.length).foldl (fun (acc : List Nat × List (Opened Nat)) i =>
      let q := if i = 0 then acc.1 else acc.1.map (· >>> o.row.folds.getD i 0)
      let q := sortDedup q
      (q, acc.2 ++ [⟨q.length, octopusSiblings (hs.getD i 0) q⟩])) (sampled, [])).2

/-! ## Expected counts -/

/-- The expected distinct leaves among `q` uniform samples of `n` leaves. -/
def expectedDistinct (n : Nat) (q : Float) : Float :=
  let n := n.toFloat
  n * (1 - Float.pow (1 - 1 / n) q)

/-- The expected siblings of a merged opening of `q` uniform samples of a `2^h`-leaf tree: at the
level of subtrees of `s` leaves, a subtree none of whose leaves is sampled beside a sibling subtree
with one sampled sends one sibling. -/
def expectedSiblings (h : Nat) (q : Float) : Float :=
  let n := (2 ^ h : Nat).toFloat
  (List.range h).foldl (fun acc k =>
    let s := (2 ^ k : Nat).toFloat
    let none1 := Float.pow (1 - s / n) q
    let none2 := Float.pow (max 0 (1 - 2 * s / n)) q
    acc + (n / s) * (none1 - none2)) 0

/-- The expected counts per stage at the row's query count, each stage's queries uniform. -/
def Opening.expectedOpened (o : Opening) : List (Opened Float) :=
  let q := o.row.queries.toFloat
  match o.encoding with
  | .merged => o.stageLeafBits.map fun h => ⟨expectedDistinct (2 ^ h) q, expectedSiblings h q⟩
  | .canopy => o.stageLeafBits.map fun h => ⟨q, q * (h - o.canopyDepth h).toFloat⟩

/-- The expected bytes of a proof of `claims` claims: what the plan table minimizes
(`Dsig.Cost.PlanTable`), at the target's digest width (`Target.digestBytes`) unless `digest` names
another (the 32-, 40- and 48-byte columns of `cost-model profile`), and at the challenge field's
`ext` bytes a symbol (`40` for `GF(2^320)`; `Dsig.Cost.FieldWidth` prices `24` and `32`). -/
def Opening.expectedBytes (o : Opening) (claims : Nat) (digest : Nat := o.row.target.digestBytes)
    (ext : Nat := extBytes) : Bytes Float :=
  o.bytesWith Nat.toFloat claims o.expectedOpened digest ext

/-! ## The hiding plan's layout -/

/-- Wholly uniform rows of a 128-bit hiding plan (`MIN_UNIFORM_ROWS_128`). -/
def uniformRows128 : Nat := 16

/-- The table of a hiding opening (`UniformPlan`): the row's opening, `uniformRows` uniform rows of
the first fold's `2^f0`, and a pad block of `2^padBits q` words a data row, `padBits q =
⌈log2 (q + 2)⌉` (`SemTurnPlan.padBits`). -/
structure HidingPlan where
  opening : Opening
  uniformRows : Nat := uniformRows128
  deriving Repr

namespace HidingPlan

def f0 (p : HidingPlan) : Nat := p.opening.f0
def rows (p : HidingPlan) : Nat := 2 ^ p.f0
def rowBits (p : HidingPlan) : Nat := p.opening.wordVars - p.f0
def pad (p : HidingPlan) : Nat := padBits p.opening.row.queries
def tableWords (p : HidingPlan) : Nat := 2 ^ p.opening.wordVars

/-- The words left to the caller (`UniformPlan::data_words`). -/
def dataWords (p : HidingPlan) : Nat :=
  (p.rows - p.uniformRows) * (2 ^ p.rowBits - 2 ^ p.pad)

/-- The words the plan reserves: the uniform rows and every data row's pad block. -/
def reservedWords (p : HidingPlan) : Nat := p.tableWords - p.dataWords

/-- A row's hiding needs five words of its pad block beyond the opened fibers. -/
def padOk (p : HidingPlan) : Bool := decide (p.opening.row.queries + 5 ≤ 2 ^ p.pad)

/-- `UniformPlan::check_shape(claims, opened)`: the columns the general-position check works on
fit a row. With `J` uniform rows the syzygies are generated by `J - 5` per column in degrees up to
`⌈5 / (J - 5)⌉ + 1`; the check needs `320 claims + 20 f0 + 24` words of multiples. -/
def checkShape (p : HidingPlan) (claims opened : Nat) : Bool :=
  let need := 320 * claims + 20 * p.f0
  let perColumn := p.uniformRows - 5
  if opened > 2 ^ p.pad || perColumn = 0 then false else
  let deg := (5 + perColumn - 1) / perColumn + 1
  let multiples := (need + 24 + perColumn - 1) / perColumn
  let total := opened + multiples + deg
  decide (Nat.log2 (2 * total - 1) ≤ p.rowBits)

/-- What a hiding plan needs of its layout (`UniformPlan::validate`, the SemVM schedule's pad
condition). -/
def valid (p : HidingPlan) : Bool :=
  decide (16 ≤ p.uniformRows) && decide (p.uniformRows < p.rows) && decide (p.pad < p.rowBits)
    && p.checkShape 1 p.opening.row.queries && p.padOk


end HidingPlan

end Dsig.Cost
