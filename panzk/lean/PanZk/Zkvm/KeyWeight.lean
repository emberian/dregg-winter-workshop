import Dsig.Sheetpan.Regions
import Dsig.Sheetpan.Shift

/-! # The weight and correction of one recursion key at a lifted point

The public linear query of one cycle key (`UnifiedStepCo::linear_query` in
`dsig-sheetpan/src/unified.rs`, with empty pins, the prior claims' scales
skipped (`Key.priors` of them), no supplied link value, no finals and zero
FFT answers) with the alpha scales, the transcript's `zeta` and the squeeze's `zeta` replaced
by independent power ladders. The result is the pair `(correction, weight)`;
`Maps::at` (`transition/prefix/cycle.rs`) blends `weight + b · correction`
over the keys. `Dsig.Sheetpan.KeyWeightC` is the scalar code `Maps::at`
runs, equal to this definition by `PanZk.Zkvm.KeyWeightCMain.compiled_eq`.

The evaluator is written over any type with `+`, `*`, `0` and `1`, for a
ring of characteristic two (an equality factor is `1 + x`), and over the
constants `Consts` of that ring. At `BinExt320` it is a polynomial map of
the point; its degree along lines is `PanZk.Zkvm.KeyWeightDegree`.

One contribution per row of `docs/notes/cycle-degree.md`'s table:

* `wordWeight`, `wordConst`, `wordCross`: 64-bit word regions
  (`StructuredWordCo::eval_region_weight`, `eval_region_const_sum`, and the
  cross-segment `b` operands of `linear_query`);
* `extWeight`, `extConst`: extension regions with their zero tails
  (`RowSimdBinExtCo::eval_region_weight`, `eval_region_const_sum`), the
  Frobenius basis constants entering as `Consts.xFrob` and `Consts.yPow`;
* `linkWeight`, `dynWeight`: the static copy and XOR incidence
  (`UnifiedStepSpec::link_weight`) and the dynamic pin weight;
* `fftWeight`: the codeword and coefficient claims
  (`Radix4FftGkrSpec::eval_weight`);
* `trWeight`, `trTarget`, `sqWeight`: transcript and squeeze schedules at
  independent binary powers;
* `scale`: the alpha scale of index `j`, the product of the ladder entries
  selected by the set bits of `j`.

Where `linear_query` takes a faster route to the same polynomial in the
non-lifted verifier (equality tables instead of products, the factored
fixed-slot link sums, the sparse pruning of zero states), the definition here
takes the direct one.
-/

namespace PanZk.Zkvm.KeyWeight

open Dsig.Sheetpan

set_option autoImplicit false

/-! ## Sums, products and equality kernels -/

section kernels

variable {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]

/-- `Σ_{a ∈ xs} f a`, in list order. -/
def sumMap {α : Type} (xs : List α) (f : α → R) : R :=
  xs.foldr (fun a acc => f a + acc) 0

/-- `Π_{a ∈ xs} f a`, in list order. -/
def prodMap {α : Type} (xs : List α) (f : α → R) : R :=
  xs.foldr (fun a acc => f a * acc) 1

/-- `eq(x, b)` for one coordinate and one bit. -/
def eqBit (x : R) (b : Bool) : R := if b then x else 1 + x

/-- `eq(xs, i)`: bit `u` of `i` against `xs[u]` (`eq_at_index`). -/
def eqIdx : List R → Nat → R
  | [], _ => 1
  | x :: xs, i => eqBit x (i % 2 == 1) * eqIdx xs (i / 2)

/-- `eq(xs, ys) = Π (1 + x + y)` (`eq_eval`), pairing the common prefix. -/
def eqPair : List R → List R → R
  | x :: xs, y :: ys => (1 + x + y) * eqPair xs ys
  | _, _ => 1

/-- `xs` padded with zeros to length `n` (`Vec::resize`). -/
def padTo (n : Nat) (xs : List R) : List R := xs ++ List.replicate (n - xs.length) 0

/-- The value `dp[s]` of a state vector. -/
def at8 (dp : List R) (s : Nat) : R := dp.getD s 0

/-- One bit of `eq_shifted_range`: the state is `4 carry + 2 ge + lt`.
    `p xb yb` is `eq(r[u], xb) eq(rho[u], yb)`. -/
def shiftedStep (dp : List R) (p : Bool → Bool → R) (d lo hi full : Bool) : List R :=
  (List.range 8).map fun t =>
    sumMap (List.range 8) fun s =>
      sumMap [false, true] fun xb =>
        let carry := s / 4 % 2 == 1
        let ge := s / 2 % 2 == 1
        let lt := s % 2 == 1
        let sum := xb.toNat + d.toNat + carry.toNat
        let nge := if xb && !lo then true else if !xb && lo then false else ge
        let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
        if 4 * (sum / 2) + 2 * nge.toNat + nlt.toNat == t then
          at8 dp s * p xb (sum % 2 == 1)
        else 0

/-- The carry and bound recurrence over bits `u, u + 1, …`. -/
def shiftedRun (delta lo hi : Nat) (full : Bool) : Nat → List R → List R → List R → List R
  | u, ru :: rs, hu :: hs, dp =>
    shiftedRun delta lo hi full (u + 1) rs hs
      (shiftedStep dp (fun xb yb => eqBit ru xb * eqBit hu yb)
        (delta.testBit u) (lo.testBit u) (full || hi.testBit u) full)
  | _, _, _, dp => dp

/-- `Σ_{t < count} eq(r, baseR + t) eq(rho, baseRho + t)` (`eq_shifted_range`). -/
def shifted (r rho : List R) (baseR baseRho count : Nat) : R :=
  let l := r.length
  if count = 0 then 0
  else if l = 0 then 1
  else if baseR = 0 ∧ baseRho = 0 ∧ count = 2 ^ l then eqPair r rho
  else
    let endR := baseR + count
    let delta := (baseRho + 2 ^ l - baseR % 2 ^ l) % 2 ^ l
    let full := endR == 2 ^ l
    let init := (List.range 8).map fun s => if s == 2 + full.toNat then (1 : R) else 0
    let dp := shiftedRun delta baseR endR full 0 r rho init
    at8 dp 3 + at8 dp 7

/-- One bit of `eq_range_sum`: the state is `2 ge + lt`. -/
def rangeStep (dp : List R) (ru : R) (lo hi full : Bool) : List R :=
  (List.range 4).map fun t =>
    sumMap (List.range 4) fun s =>
      sumMap [false, true] fun xb =>
        let ge := s / 2 % 2 == 1
        let lt := s % 2 == 1
        let nge := if xb && !lo then true else if !xb && lo then false else ge
        let nlt := if full then true else if !xb && hi then true else if xb && !hi then false else lt
        if 2 * nge.toNat + nlt.toNat == t then at8 dp s * eqBit ru xb else 0

def rangeRun (lo hi : Nat) (full : Bool) : Nat → List R → List R → List R
  | u, ru :: rs, dp =>
    rangeRun lo hi full (u + 1) rs (rangeStep dp ru (lo.testBit u) (full || hi.testBit u) full)
  | _, [], dp => dp

/-- `Σ_{base ≤ l < base + count} eq(r, l)` (`eq_range_sum`). -/
def rangeSum (r : List R) (base count : Nat) : R :=
  let l := r.length
  if count = 0 then 0
  else if base = 0 ∧ count = 2 ^ l then 1
  else
    let full := base + count == 2 ^ l
    let init := (List.range 4).map fun s => if s == 2 + full.toNat then (1 : R) else 0
    at8 (rangeRun base (base + count) full 0 r init) 3

/-- `Σ_{t < count} eq(r, baseR + t) eq(rho, baseRho + 2 t)` (`eq_child_range`). -/
def child (r rho : List R) (baseR baseRho count : Nat) : R :=
  let l := r.length
  if count = 0 then 0
  else
    let rho0 := eqBit (rho.getD 0 0) (baseRho % 2 == 1)
    let top := r.getD (l - 1) 0
    let rLo := r.take (l - 1)
    let half := 2 ^ (l - 1)
    let endR := baseR + count
    let low := if baseR < half then
        (1 + top) * rho0 * shifted rLo (rho.drop 1) baseR (baseRho / 2) (min endR half - baseR)
      else 0
    let high := if endR > half then
        let start := max baseR half
        top * rho0 * shifted rLo (rho.drop 1) (start - half) (baseRho / 2 + (start - baseR)) (endR - start)
      else 0
    low + high

/-- `Σ_{t < count} eq(r, baseR + t) eq(rho, baseRho + 4 t)` (`eq_stride4_range`). -/
def stride4 (r rho : List R) (baseR baseRho count : Nat) : R :=
  let l := r.length
  if count = 0 then 0
  else
    let rhoLo := eqIdx (rho.take 2) (baseRho % 4)
    let quarter := 2 ^ (l - 2)
    let endR := baseR + count
    sumMap (List.range 4) fun q =>
      let qLo := q * quarter
      if endR ≤ qLo ∨ baseR ≥ qLo + quarter then 0
      else
        let lo := max baseR qLo
        let hi := min endR (qLo + quarter)
        eqIdx (r.drop (l - 2)) q * rhoLo *
          shifted (r.take (l - 2)) (rho.drop 2) (lo - qLo) (baseRho / 4 + (lo - baseR)) (hi - lo)

/-- `Σ_{start ≤ l < start + count} eq(r, l) eq(rho, lane.resolve l)` (`LaneRef::eval_weight`). -/
def laneWeight (lane : LaneRef) (r rho : List R) (start count : Nat) : R :=
  match lane with
  | .same => shifted r rho start start count
  | .shift d => shifted r rho start ((start : Int) + d).toNat count
  | .child off => child r rho start ((2 * start : Nat) + off).toNat count
  | .stride4 off => stride4 r rho start ((4 * start : Nat) + off).toNat count
  | .fixed fl => rangeSum r start count * eqIdx rho fl

end kernels

/-! ## Constants, layout and the key -/

/-- The constants the evaluator multiplies by. At `BinExt320`: a word as an
    element of `GF(2^64) ⊂ E`, an element from its limbs, `X^(2^t)` and
    `(Y^(2^f))^k` (`dsig_slab::binext_mul`'s `frob_tables`). -/
structure Consts (R : Type) where
  gf : UInt64 → R
  ext : Limbs → R
  xFrob : Nat → R
  yPow : Nat → Nat → R

/-- A segment of the table: `2 ^ vars` bits from bit `offset`. -/
structure Seg where
  vars : Nat
  offset : Nat
  deriving Repr, Inhabited

structure Layout where
  bitVars : Nat
  segs : List Seg
  deriving Repr, Inhabited

def Layout.seg (L : Layout) (i : Nat) : Seg := L.segs.getD i default

/-- The first word of segment `i` (`Layout::word_range(i).start`). -/
def Layout.wordStart (L : Layout) (i : Nat) : Nat := (L.seg i).offset / 64

/-- A registered word region with its row-variable floor (`StructWordRegion`). -/
structure WordRegion where
  region : WRegion
  minRowVars : Nat := 0
  deriving Repr, Inhabited

/-- `LinkTripleRule`. -/
structure Triple where
  aSeg : Nat
  aBase : Nat := 0
  aStride : Nat := 0
  bSeg : Nat
  bBase : Nat := 0
  bStride : Nat := 0
  cSeg : Nat
  cBase : Nat := 0
  cStride : Nat := 0
  count : Nat := 1
  triples : List (Nat × Nat × Nat)
  deriving Repr, Inhabited

/-- `Radix4FftGkrSpec`, as far as its weight reads it. `tuple` is
    `CodewordOrder::Tuple`. -/
structure Fft where
  tuple : Bool
  finalVars : Nat
  logInvRate : Nat
  batchVars : Nat
  cwSeg : Nat
  coeffsSeg : Nat
  coeffsSub : Nat
  deriving Repr, Inhabited

def Fft.dFinal (f : Fft) : Nat := f.finalVars + f.logInvRate

/-- `PadRun`. -/
structure PadRun where
  pStart : Nat
  pStride : Nat
  count : Nat
  kWords : Nat
  deriving Repr, Inhabited

/-- `WitnessSpan`; `slots` is `WitnessElemKind::BinExtSlots` with `elems`
    slots, otherwise `RawWords` with `elems` words. -/
structure WitnessSpan where
  offset : Nat
  seg : Nat
  base : Nat
  stride : Nat
  count : Nat
  streamStride : Nat
  slots : Bool
  elems : Nat
  deriving Repr, Inhabited

def WitnessSpan.words (s : WitnessSpan) : Nat := if s.slots then 5 * s.elems else s.elems

/-- `ConstWordsEntry`. -/
structure ConstEntry where
  wordOffset : Nat
  wordLen : Nat
  occurrences : List (Nat × Nat × Nat)
  deriving Repr, Inhabited

/-- `ConstWordsTable`, as far as the weight reads it. -/
structure ConstTable where
  seg : Nat
  base : Nat
  entries : List ConstEntry
  deriving Repr, Inhabited

/-- `TranscriptCheckSpec`. -/
structure Transcript where
  keccakSeg : Nat
  tCalls : Nat
  padRuns : List PadRun
  constRuns : List (Nat × List UInt64)
  table : Option ConstTable
  spans : List WitnessSpan
  restarts : List Nat
  deriving Repr, Inhabited

/-- `SqueezeCallRun`. -/
structure CallRun where
  pStart : Nat
  pStride : Nat
  count : Nat
  used : Nat
  offset : Nat
  deriving Repr, Inhabited

/-- `SqueezeDstSpan`. -/
structure DstSpan where
  offset : Nat
  stride : Nat
  seg : Nat
  base : Nat
  strideWords : Nat
  count : Nat
  elemWords : Nat
  deriving Repr, Inhabited

/-- `SqueezeCheckSpec`. -/
structure Squeeze where
  keccakSeg : Nat
  runs : List CallRun
  spans : List DstSpan
  deriving Repr, Inhabited

/-- What the key weight reads of a registered key (`Key` of `cycle.rs`: the
    layout and the `UnifiedStepSpec`), with the lookup and ring Frobenius
    schedules absent and the FFT, transcript and squeeze present, as the
    lifted call requires. `priors` is how many prior claims the key's
    unified argument takes (`UnifiedStepCo::prior_claims`): their scales
    come first, so a region's scale index starts there. -/
structure Key where
  layout : Layout
  words : List WordRegion
  exts : List Region
  ranges : List Link
  triples : List Triple
  dynamic : List Nat
  minLinkDims : Nat × Nat × Nat
  fft : Fft
  transcript : Transcript
  squeeze : Squeeze
  priors : Nat
  deriving Repr, Inhabited

/-! ## Shapes -/

/-- One past the last stream word, in bits (`bits(end - 1)`). -/
def bitsOf (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `n.max(1).next_power_of_two().trailing_zeros()`: the bits of `max n 1 - 1`. -/
def ceilLog2 (n : Nat) : Nat := bitsOf (max n 1 - 1)

def WordRegion.rowVars (r : WordRegion) : Nat := max (ceilLog2 r.region.rows.length) r.minRowVars
def WordRegion.segVars (r : WordRegion) : Nat := 6 + r.region.wordVars + r.region.laneVars
def WordRegion.outerVars (r : WordRegion) : Nat := 6 + r.rowVars + r.region.laneVars

def _root_.Dsig.Sheetpan.Region.rowVars (r : Region) : Nat := max (ceilLog2 r.rows.length) r.minRowVars
def _root_.Dsig.Sheetpan.Region.segVars (r : Region) : Nat := 9 + r.slotVars + r.laneVars
def _root_.Dsig.Sheetpan.Region.outerVars (r : Region) : Nat := r.rowVars + r.laneVars

/-- The lanes whose high words are zero (`tail_lane_range`). -/
def _root_.Dsig.Sheetpan.Region.tail (r : Region) : Nat × Nat :=
  let n := 2 ^ r.laneVars
  (min r.tailStart n, match r.tailEnd with | none => n | some e => min e n)

def Key.maxOuter (k : Key) : Nat :=
  max ((k.words.map WordRegion.outerVars).foldr max 0) ((k.exts.map Region.outerVars).foldr max 0)

def Key.maxSlot (k : Key) : Nat := (k.exts.map Region.slotVars).foldr max 0
def Key.maxLane (k : Key) : Nat := (k.exts.map Region.laneVars).foldr max 0

/-- `UnifiedStepSpec::link_dims`. -/
def Key.linkDims (k : Key) : Nat × Nat × Nat :=
  let r := max (max k.ranges.length k.triples.length) (max k.dynamic.length 1)
  let l := max ((k.ranges.map (·.count) ++ k.triples.map (·.count)).foldr max 1) 1
  let p := max ((k.ranges.map (·.pairs.length) ++ k.triples.map (·.triples.length)).foldr max 1) 1
  (max (ceilLog2 r) k.minLinkDims.1, max (ceilLog2 l) k.minLinkDims.2.1,
    max (ceilLog2 p) k.minLinkDims.2.2)

/-- `TranscriptCheckSpec::lift_width`. -/
def Transcript.liftWidth (t : Transcript) : Nat :=
  let ends := (t.tCalls * 16) ::
    (t.constRuns.map fun (b, ws) => b + ws.length) ++
    (t.spans.map fun s => s.offset + (s.count - 1) * s.streamStride + s.words) ++
    (match t.table with
      | none => []
      | some tab => tab.entries.flatMap fun e =>
          e.occurrences.map fun (b, st, c) => b + (c - 1) * st + e.wordLen)
  bitsOf (ends.foldr max 0 - 1)

/-- `SqueezeCheckSpec::lift_width`. -/
def Squeeze.liftWidth (s : Squeeze) : Nat :=
  bitsOf ((s.runs.foldr (fun r acc => r.count * r.used + acc) 0) - 1)

/-- The number of word and extension regions. -/
def Key.regions (k : Key) : Nat := k.words.length + k.exts.length

/-! ## The point -/

/-- The point of one lifted evaluation, field by field in the order
    the query draws them, and the three power ladders. -/
structure Point (R : Type) where
  outer : List R
  r0 : List R
  rBatch : List R
  rCoeffs : List R
  rho : List R
  gammaW : R
  gammaBe : R
  tailBit : List R
  tailSlot : List R
  tailLane : List R
  tauB : List R
  tauR : List R
  tauL : List R
  tauP : List R
  betaT : R
  betaF : R
  eta : R
  alpha : List R
  zeta : List R
  squeeze : List R

section eval

variable {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1]
variable (c : Consts R)

/-- The scale of index `j`: the alpha ladder's entries at the set bits of `j`. -/
def scale (alpha : List R) (j : Nat) : R :=
  prodMap (List.range 8) fun b => if j.testBit b then alpha.getD b 0 else 1

/-- The squarefree monomial of stream offset `i` over a ladder of `width`
    binary powers (`Products::powers(..).at(i)`). -/
def mono (ladder : List R) (width i : Nat) : R :=
  prodMap (List.range width) fun b => if i.testBit b then ladder.getD b 0 else 1

/-- `Π_u (1 + r_u + r_u X^(2^(f+u)))` (the low six factors of `tilde_beta_frob`,
    and `tilde_beta_gf64`). -/
def tildeRun (f : Nat) : Nat → List R → R
  | _, [] => 1
  | u, r :: rs => (1 + r + r * c.xFrob ((f + u) % 64)) * tildeRun f (u + 1) rs

/-- `tilde_beta_gf64(frob, rho[..6])`. -/
def tildeGf (frob : Nat) (rho : List R) : R := tildeRun c (frob % 64) 0 (rho.take 6)

/-- `tilde_beta_frob(frob, rho[..9])`: `Σ_b eq(rho, b) β(b)^(2^frob)` over the
    320 basis bits. -/
def tildeBeta (frob : Nat) (rho : List R) : R :=
  let f := frob % 320
  let k := (rho.drop 6).take 3
  (eqIdx k 0 + sumMap [1, 2, 3, 4] fun i => eqIdx k i * c.yPow f i) * tildeRun c f 0 (rho.take 6)

/-- `eq(rho[vars..], offset >> vars)` for segment `seg` (`seg_selector_eq`). -/
def segSel (L : Layout) (seg : Nat) (rho : List R) : R :=
  eqIdx (rho.drop (L.seg seg).vars) ((L.seg seg).offset / 2 ^ (L.seg seg).vars)

/-- The source-bit pairing of a word shift (`shift_bilinear`). -/
def shiftBilinear (op : Nat) (rJ rhoJ : List R) : R :=
  sumMap (List.range 64) fun dst =>
    match srcBit op dst with
    | some src => eqIdx rJ dst * eqIdx rhoJ src
    | none => 0

/-- The set bits of a constant word against `eq(rJ, ·)` (`const_bit_sum`). -/
def constBits (w : Nat) (rJ : List R) : R :=
  sumMap (List.range 64) fun j => if w.testBit j then eqIdx rJ j else 0

/-! ### Word regions -/

/-- One side of a word row: `Σ_terms lane · eq(rho_w, word) · shift`. -/
def wordSide (lin : WLin) (start count : Nat) (rJ rLane rhoJ rhoW rhoLane : List R) : R :=
  sumMap lin.terms fun t =>
    laneWeight t.lane rLane rhoLane start count * eqIdx rhoW t.word * shiftBilinear t.op rJ rhoJ

/-- `StructuredWordCo::eval_region_weight` at `rho[..segment_vars]`. -/
def wordWeight (reg : WRegion) (rJ rI rLane rho : List R) (gamma : R) : R :=
  let rhoJ := rho.take 6
  let rhoW := (rho.drop 6).take reg.wordVars
  let rhoLane := rho.drop (6 + reg.wordVars)
  sumMap reg.rows.zipIdx fun (row, i) =>
    if row.count = 0 then 0
    else
      eqIdx rI i *
        (wordSide row.a row.start row.count rJ rLane rhoJ rhoW rhoLane +
          gamma * (wordSide row.b row.start row.count rJ rLane rhoJ rhoW rhoLane +
            gamma * wordSide row.c row.start row.count rJ rLane rhoJ rhoW rhoLane))

/-- The cross-segment `b` operands of a word region (`linear_query`), without
    the region's scale. -/
def wordCross (L : Layout) (reg : WRegion) (rJ rI rLane rho : List R) (gamma : R) : R :=
  sumMap reg.rows.zipIdx fun (row, i) =>
    match row.cross with
    | none => 0
    | some bc =>
      if row.count = 0 then 0
      else
        let rhoW := (rho.drop 6).take bc.wordVars
        let rhoLane := (rho.drop (6 + bc.wordVars)).take bc.laneVars
        let n := max rLane.length rhoLane.length
        gamma * eqIdx rI i * segSel L bc.seg rho * shiftBilinear bc.op rJ (rho.take 6) *
          eqIdx rhoW bc.word *
          shifted (padTo n rLane) (padTo n rhoLane) row.start bc.laneBase row.count

/-- `StructuredWordCo::eval_region_const_sum`. -/
def wordConst (reg : WRegion) (rJ rI rLane : List R) (gamma : R) : R :=
  sumMap reg.rows.zipIdx fun (row, i) =>
    if row.count = 0 then 0
    else
      eqIdx rI i * rangeSum rLane row.start row.count *
        (constBits row.a.const rJ + gamma * (constBits row.b.const rJ + gamma * constBits row.c.const rJ))

/-! ### Extension regions -/

/-- The basis weight of one extension term at `rho_bit`. -/
def termBasis (t : Term) (rhoBit : List R) : R :=
  match t.gf with
  | none => tildeBeta c t.frob rhoBit
  | some w => eqIdx ((rhoBit.drop 6).take 3) w * tildeGf c t.frob rhoBit

def extSide (lin : Lin) (start count : Nat) (rLane rhoBit rhoSlot rhoLane : List R) : R :=
  sumMap lin.terms fun t =>
    laneWeight t.lane rLane rhoLane start count * eqIdx rhoSlot t.slot * termBasis c t rhoBit

/-- The slots of a region whose high words are not forced to zero. -/
def _root_.Dsig.Sheetpan.Region.packedSlots (reg : Region) : List Nat :=
  (List.range (min 64 (2 ^ reg.slotVars))).filter fun s => reg.packed.toNat.testBit s

/-- `RowSimdBinExtCo::eval_region_weight` at `rho[..segment_vars]`: the rows,
    then the zero tail on bits `320..512` of the unpacked slots. -/
def extWeight (reg : Region) (rI rLane tBit tSlot tLane rho : List R) (gamma : R) : R :=
  let rhoBit := rho.take 9
  let rhoSlot := (rho.drop 9).take reg.slotVars
  let rhoLane := rho.drop (9 + reg.slotVars)
  let rows := sumMap reg.rows.zipIdx fun (row, i) =>
    if row.count = 0 then 0
    else
      eqIdx rI i *
        (extSide c row.a row.start row.count rLane rhoBit rhoSlot rhoLane +
          gamma * (extSide c row.b row.start row.count rLane rhoBit rhoSlot rhoLane +
            gamma * extSide c row.c row.start row.count rLane rhoBit rhoSlot rhoLane))
  let tauK := (tBit.drop 6).take 3
  let rhoK := (rhoBit.drop 6).take 3
  let high := sumMap [5, 6, 7] fun k => eqIdx tauK k * eqIdx rhoK k
  let slots := eqPair tSlot rhoSlot + sumMap reg.packedSlots fun s => eqIdx tSlot s * eqIdx rhoSlot s
  let (ts, te) := reg.tail
  let lanes := if ts = 0 ∧ te - ts = 2 ^ reg.laneVars then eqPair tLane rhoLane
    else shifted tLane rhoLane ts ts (te - ts)
  rows + gamma * gamma * gamma * slots * lanes * eqPair (tBit.take 6) (rhoBit.take 6) * high

/-- `RowSimdBinExtCo::eval_region_const_sum`. -/
def extConst (reg : Region) (rI rLane : List R) (gamma : R) : R :=
  sumMap reg.rows.zipIdx fun (row, i) =>
    if row.count = 0 then 0
    else
      eqIdx rI i * rangeSum rLane row.start row.count *
        (c.ext row.a.const + gamma * (c.ext row.b.const + gamma * c.ext row.c.const))

/-! ### Links -/

/-- `Σ_{l < count} eq(tauL, l) eq(rhoHi, base + (l << stride))`
    (`eval_strided_word_sum`), the shorter point padded with zeros. -/
def strided (tauL rhoHi : List R) (base stride count : Nat) : R :=
  if count = 0 then 0
  else
    let hi := rhoHi.drop stride
    let n := max tauL.length hi.length
    eqIdx (rhoHi.take stride) (base % 2 ^ stride) *
      shifted (padTo n tauL) (padTo n hi) 0 (base / 2 ^ stride) count

/-- The static copy and XOR incidence (`UnifiedStepSpec::link_weight`), at
    `rho[6..]`. A single-lane range reads its words directly. -/
def linkWeight (k : Key) (tauR tauL tauP : List R) (betaT : R) (rhoHi : List R) : R :=
  let L := k.layout
  let ranges := sumMap k.ranges.zipIdx fun (r, ri) =>
    if r.count = 0 then 0
    else
      let s := L.wordStart r.srcSeg + r.srcBase
      let d := L.wordStart r.dstSeg + r.dstBase
      eqIdx tauR ri *
        if r.count = 1 ∧ rhoHi.length ≤ 26 then
          eqIdx tauL 0 * sumMap r.pairs.zipIdx fun ((sw, dw), pi) =>
            eqIdx tauP pi * (eqIdx rhoHi (s + sw) + eqIdx rhoHi (d + dw))
        else
          sumMap r.pairs.zipIdx fun ((sw, dw), pi) =>
            eqIdx tauP pi *
              (strided tauL rhoHi (s + sw) r.srcStride r.count +
                strided tauL rhoHi (d + dw) r.dstStride r.count)
  let triples := sumMap k.triples.zipIdx fun (t, ti) =>
    if t.count = 0 then 0
    else
      let a := L.wordStart t.aSeg + t.aBase
      let b := L.wordStart t.bSeg + t.bBase
      let cc := L.wordStart t.cSeg + t.cBase
      betaT * eqIdx tauR ti * sumMap t.triples.zipIdx fun ((aw, bw, cw), pi) =>
        eqIdx tauP pi *
          (strided tauL rhoHi (a + aw) t.aStride t.count +
            strided tauL rhoHi (b + bw) t.bStride t.count +
            strided tauL rhoHi (cc + cw) t.cStride t.count)
  ranges + triples

/-- The dynamic pin weight: statement word `i` at word `dynamic[i]`. -/
def dynWeight (k : Key) (tauR rhoHi : List R) : R :=
  sumMap k.dynamic.zipIdx fun (wp, fi) => eqIdx tauR fi * eqIdx rhoHi wp

/-! ### FFT -/

/-- `Radix4FftGkrSpec::eval_weight` with its scales. -/
def fftWeight (L : Layout) (f : Fft) (r0 rBatch rCoeffs rho : List R) (scCw scCoeffs : R) : R :=
  let d := f.dFinal
  let (pos, limb) := if f.tuple then (9, 6) else (6, 6 + d)
  let cw := L.seg f.cwSeg
  let rhoCwBit := rho.take 6 ++ (rho.drop limb).take 3
  let block := cw.vars - f.batchVars
  let wCw := scCw * segSel L f.cwSeg rho * eqPair rBatch ((rho.drop block).take f.batchVars) *
    eqPair r0 ((rho.drop pos).take d) * tildeBeta c 0 rhoCwBit
  let cs := L.seg f.coeffsSeg
  let coeffVars := 9 + f.finalVars
  let blocks := coeffVars + f.batchVars
  let wCoeffs := scCoeffs * segSel L f.coeffsSeg rho *
    eqIdx ((rho.drop blocks).take (cs.vars - blocks)) (f.coeffsSub / 2 ^ f.batchVars) *
    eqPair rBatch ((rho.drop coeffVars).take f.batchVars) *
    tildeBeta c 0 (rho.take 9) * eqPair rCoeffs ((rho.drop 9).take f.finalVars)
  wCw + wCoeffs

/-! ### Transcript and squeeze at independent powers -/

/-- `DOMAIN_DUPLEX`. -/
def domainDuplex : UInt64 := 0x30
/-- `PAD_TOP_WORD`. -/
def padTop : UInt64 := (0x80 : UInt64) <<< 56

/-- `TranscriptCheckSpec::eval_public_target_lifted`. -/
def trTarget (t : Transcript) (ladder : List R) (eta : R) : R :=
  let w := t.liftWidth
  let value := sumMap t.constRuns fun (base, ws) =>
    sumMap ws.zipIdx fun (word, j) => if word = 0 then 0 else mono ladder w (base + j) * c.gf word
  let top := sumMap (List.range t.tCalls) fun p => mono ladder w (p * 16)
  let domain := sumMap t.padRuns fun r =>
    sumMap (List.range r.count) fun i =>
      let base := (r.pStart + i * r.pStride) * 16
      if r.kWords = 16 then eta * mono ladder w base else mono ladder w (base + r.kWords)
  value + top * eta * c.gf padTop + domain * c.gf domainDuplex

/-- `TranscriptCheckSpec::starts_fresh`. -/
def Transcript.fresh (t : Transcript) (p : Nat) : Bool := p == 0 || t.restarts.contains p

/-- `TranscriptCheckSpec::eval_weight_lifted`, without its scale. -/
def trWeight (L : Layout) (t : Transcript) (ladder : List R) (eta : R) (rho : List R) : R :=
  let w := t.liftWidth
  let rhoHi := rho.drop 6
  let rate := (1 + rho.getD 10 0) * prodMap (List.range 4) (fun i =>
      1 + rho.getD (6 + i) 0 + rho.getD (6 + i) 0 * ladder.getD i 0) +
    eta * eqIdx ((rho.drop 6).take 5) 16
  let k := L.seg t.keccakSeg
  let half := 2 ^ (k.vars - 12)
  let first := k.offset / 2 ^ 11
  let lane := rho.drop 11
  let taps := sumMap (List.range t.tCalls) fun p =>
    mono ladder w (16 * p) *
      (eqIdx lane (first + p) + if t.fresh p then 0 else eqIdx lane (first + half + p - 1))
  let chain := if t.tCalls = 0 then 0 else rate * taps
  let spans := sumMap t.spans fun s =>
    sumMap (List.range s.count) fun i =>
      let word := L.wordStart s.seg + s.base + i * s.stride
      let off := s.offset + i * s.streamStride
      sumMap (List.range s.words) fun j =>
        let address := if s.slots then word + j / 5 * 8 + j % 5 else word + j
        mono ladder w (off + j) * eqIdx rhoHi address
  let table := match t.table with
    | none => 0
    | some tab =>
      let base := L.wordStart tab.seg + tab.base
      sumMap tab.entries fun e =>
        sumMap (List.range e.wordLen) fun j =>
          (sumMap e.occurrences fun (start, stride, count) =>
            sumMap (List.range count) fun i => mono ladder w (start + i * stride + j)) *
          eqIdx rhoHi (base + e.wordOffset + j)
  tildeGf c 0 rho * (chain + spans + table)

/-- `SqueezeCheckSpec::eval_weight_lifted`, without its scale. -/
def sqWeight (L : Layout) (s : Squeeze) (ladder rho : List R) : R :=
  let w := s.liftWidth
  let rhoHi := rho.drop 6
  let k := L.seg s.keccakSeg
  let output := k.offset / 64 + 2 ^ k.vars / 64 / 2
  let runs := sumMap s.runs fun r =>
    sumMap (List.range r.count) fun i =>
      let word := output + 32 * (r.pStart + i * r.pStride)
      let off := r.offset + i * r.used
      sumMap (List.range r.used) fun j => eqIdx rhoHi (word + j) * mono ladder w (off + j)
  let spans := sumMap s.spans fun d =>
    sumMap (List.range d.count) fun i =>
      let word := L.wordStart d.seg + d.base + i * d.strideWords
      let off := d.offset + i * d.stride
      sumMap (List.range d.elemWords) fun j => eqIdx rhoHi (word + j) * mono ladder w (off + j)
  tildeGf c 0 rho * (runs + spans)

/-! ### One key -/

/-- The row and lane coordinates of a word region in the outer point. -/
def WordRegion.rI (r : WordRegion) (outer : List R) : List R := (outer.drop 6).take r.rowVars
def WordRegion.rLane (r : WordRegion) (outer : List R) : List R :=
  (outer.drop (6 + r.rowVars)).take r.region.laneVars
def _root_.Dsig.Sheetpan.Region.rI (r : Region) (outer : List R) : List R := outer.take r.rowVars
def _root_.Dsig.Sheetpan.Region.rLane (r : Region) (outer : List R) : List R := (outer.drop r.rowVars).take r.laneVars

/-- The public correction `a_k` of `linear_query`: the regions' constant sums
    and the transcript's public target, each at its scale. -/
def Key.correction (k : Key) (p : Point R) : R :=
  let rJ := p.outer.take 6
  let nw := k.words.length
  let N := k.regions
  let P := k.priors
  let words := sumMap k.words.zipIdx fun (r, m) =>
    scale p.alpha (P + m) * wordConst r.region rJ (r.rI p.outer) (r.rLane p.outer) p.gammaW
  let exts := sumMap k.exts.zipIdx fun (r, m) =>
    scale p.alpha (P + nw + m) * extConst c r (r.rI p.outer) (r.rLane p.outer) p.gammaBe
  words + exts + scale p.alpha (N + P + 3) * trTarget c k.transcript p.zeta p.eta

/-- The weight `w_k` of `linear_query` at `rho`. -/
def Key.weight (k : Key) (p : Point R) : R :=
  let L := k.layout
  let rJ := p.outer.take 6
  let rho := p.rho
  let nw := k.words.length
  let N := k.regions
  let P := k.priors
  let words := sumMap k.words.zipIdx fun (r, m) =>
    let rI := r.rI p.outer
    let rLane := r.rLane p.outer
    scale p.alpha (P + m) *
      (segSel L r.region.seg rho * wordWeight r.region rJ rI rLane (rho.take r.segVars) p.gammaW +
        wordCross L r.region rJ rI rLane rho p.gammaW)
  let exts := sumMap k.exts.zipIdx fun (r, m) =>
    scale p.alpha (P + nw + m) * segSel L r.seg rho *
      extWeight c r (r.rI p.outer) (r.rLane p.outer) (p.tailBit.take 9)
        (p.tailSlot.take r.slotVars) (p.tailLane.take r.laneVars) (rho.take r.segVars) p.gammaBe
  let rhoHi := rho.drop 6
  let links := scale p.alpha (N + P) *
    (eqPair p.tauB (rho.take 6) * linkWeight k p.tauR p.tauL p.tauP p.betaT rhoHi +
      p.betaF * tildeGf c 0 rho * dynWeight k p.tauR rhoHi)
  let fft := fftWeight c L k.fft p.r0 p.rBatch p.rCoeffs rho (scale p.alpha (N + P + 1)) (scale p.alpha (N + P + 2))
  let tr := scale p.alpha (N + P + 3) * trWeight c L k.transcript p.zeta p.eta rho
  let sq := scale p.alpha (N + P + 4) * sqWeight c L k.squeeze p.squeeze rho
  words + exts + links + fft + tr + sq

end eval

/-! ## The point from the query coordinates -/

/-- `coords[a .. a + n]`. -/
def slice {α : Type} (xs : List α) (a n : Nat) : List α := (xs.drop a).take n

/-- How many query coordinates the key weight draws for `k` on a table of
    `n` variables (`sp_draws` refuses any other length). -/
def Key.draws (k : Key) : Nat :=
  let (r, l, p) := k.linkDims
  k.maxOuter + k.fft.dFinal + k.fft.batchVars + k.fft.finalVars + k.layout.bitVars + 1 +
    (if k.words.isEmpty then 0 else 1) +
    (if k.exts.isEmpty then 0 else 1 + 9 + k.maxSlot + k.maxLane) +
    6 + r + l + p + 2 + 2 + 1

/-- The point of the query's draws from `coords` with the ladders of
    `Maps::power`: `alpha[0]`, `zeta[0]` and `squeeze[0]` are the query's
    own coordinates at the three taps. A key without word (or extension)
    regions draws no word (or extension) gamma; its field is unused. -/
def Key.point {R : Type} [OfNat R 0] (k : Key) (coords alpha zeta squeeze : List R) : Point R :=
  let (rv, lv, pv) := k.linkDims
  let o0 := 0
  let o1 := o0 + k.maxOuter
  let o2 := o1 + k.fft.dFinal
  let o3 := o2 + k.fft.batchVars
  let o4 := o3 + k.fft.finalVars
  let o5 := o4 + k.layout.bitVars
  -- `alpha_in` at `o5`.
  let gw := o5 + 1
  let gb := gw + (if k.words.isEmpty then 0 else 1)
  let tb := gb + (if k.exts.isEmpty then 0 else 1)
  let ts := tb + (if k.exts.isEmpty then 0 else 9)
  let tl := ts + (if k.exts.isEmpty then 0 else k.maxSlot)
  let b := tl + (if k.exts.isEmpty then 0 else k.maxLane)
  let r := b + 6
  let l := r + rv
  let pp := l + lv
  let bt := pp + pv
  { outer := slice coords o0 k.maxOuter
    r0 := slice coords o1 k.fft.dFinal
    rBatch := slice coords o2 k.fft.batchVars
    rCoeffs := slice coords o3 k.fft.finalVars
    rho := slice coords o4 k.layout.bitVars
    gammaW := coords.getD gw 0
    gammaBe := coords.getD gb 0
    tailBit := slice coords tb (if k.exts.isEmpty then 0 else 9)
    tailSlot := slice coords ts (if k.exts.isEmpty then 0 else k.maxSlot)
    tailLane := slice coords tl (if k.exts.isEmpty then 0 else k.maxLane)
    tauB := slice coords b 6
    tauR := slice coords r rv
    tauL := slice coords l lv
    tauP := slice coords pp pv
    betaT := coords.getD bt 0
    betaF := coords.getD (bt + 1) 0
    eta := coords.getD (bt + 3) 0
    alpha, zeta, squeeze }

end PanZk.Zkvm.KeyWeight
