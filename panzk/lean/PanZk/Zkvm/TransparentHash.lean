import PanZk.Zkvm.TransparentLinks
import Dsig.Emit.MlDsa.Spec
import Dsig.Piop.KeccakRmfe

/-! # The hash coprocessors' transparent verifiers

Four families of `TransparentEmit.families`, each a `TransparentVm.VM` program that follows
one Rust verifier in the transparent mode:

* `sponge`: `dsig_slab::keccak::KeccakSponge1BlockCo::verify` (full 25-word state + pad check);
* `sponge_io`: `dsig_slab::keccak::KeccakSpongeIoCo::verify`, the runs `companion` (one per
  aligned sponge port of an active region, `SemVmProgram::companion_co`) and `keccak`
  (`SemVmProgram::sponge_co`, the compact I/O-only 12-word sponge table of hash operations);
* `perm`: `dsig_slab::keccak_in_place::KeccakInPlaceCo::verify_in`, the run `perm`
  (`SemVmProgram::perm_co`: every permutation port of every active region);
* `aligned_link`: `dsig_slab::aligned_link::AlignedLinkCo::verify_in`, the run `aligned_link`
  (`SemVmProgram::aligned_co`: every aligned sponge port against its companion).

The first three run `dsig_keccak_gkr::verify_with_r0` (`gkr` / `gkrFrom`): twelve or twenty-four
layers, each a product polynomial checked against the claim, sum-checks over the packs and the bit
positions, and the round's linear map applied to the claim's weights.

**What they check.** `sponge`: every instance's `Output` half is the permutation of its `Input`
half (the GKR), and every bit of an `Input` from byte `msg_bytes` on is the public padding
(`dsig_slab::keccak`'s pad check, one degree-2 sum-check over the instance and bit variables).
`sponge_io`: each 16-word slot holds 8 input words (`0..8`) and 4 digest words (`8..12`); the
digest-only GKR (`Row.top256`) checks the 4 digest words against `Keccak-p` of the virtual padded
64-byte input, and `assertEq inV ((1 + w_3)(1 + w_4) inMsgV + padEvalIo dom)` ties the GKR input
claim directly to words `0..8` with no pad sum-check (`Dsig.Piop.KeccakSpongeIoSound`).
`perm`: in every lane of every host, the 25 output words of every port are the permutation of
its 25 input words, the instances past the last block permuting the zero state; the GKR's two
boundary claims are reduced to one claim per host by the ports-as-rows gather. `aligned_link`:
in every lane of every host, each port's words are the columns of the lane's entry of its
companion.

**What they export.** Their table claims and nothing else, in the order the native verifier
returns them, each the table point followed by the value (`sponge` and `sponge_io` pass their
claims' selector coordinates unread: the closing step checks them, `exportLifted`): `sponge` the
GKR's `Output` and `Input` claims and the pad claim; `sponge_io` only the `Output` (words `8..12`)
and `Input` (words `0..8`) claims; `perm` per boundary (`Output`, then `Input`) one claim per
host; `aligned_link` per host the host's claim, then one per port on its companion. Whoever
opens the child's table is responsible for those values.

**What they take as given.** Nothing. The segment index word a `sponge` run absorbs is
pinned (`absorbPinned`): the book checks it in the emitter's step of pinned words, not in the
run's program. Every scalar the native verifier uses is computed here
from the drawn values: the round's `theta`, `rho` and `pi` applied to the position weights
(`dsig_keccak_gkr::wiring::linear_sides`, factored over the six bit and five lane variables),
the round constant's image (`iota_sides`), the RMFE place weights and projection, the
`Keccak-p` image of the zero state that pads `perm`'s instances, the padding's weight. The
shape comes from `runs.txt`, as the natural numbers the `transparent_shape` of each Rust
coprocessor writes (`parseSponge`, `parsePerm`, `parseAligned`).

**Where the form differs from Rust (not the meaning).** `draw_generator` draws `s` again
while it lies in a proper subfield (probability below `2^-159`); the program draws it once, and
a transcript that redrew has another call schedule, which the emitter refuses. Sum-check rounds
are reduced in transcript order rather than by the Rust verifier's backwards expansion. The
product polynomial's projection is summed by place (`Σ_i μ_i Σ_{c ∈ PROJECT[i]} U_c`) rather
than by coefficient. A folded row's `a + β (b + β c)` over the three projected `chi` sides is
taken lane by lane against 25 weights computed once per layer (`laneWeights`), shared by the
row's linear weight and its round-constant weight. Sums over the `eq` tables of 2048 bit
positions (the pad weight, `top_iota_eval`) are closed forms of the same products, and a
multiplication by a known one or zero is not emitted. -/

namespace PanZk.Zkvm.TransparentHash

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Seg SegClaims wordRuns Parse nat many seg prod dot eqFactors eqIndexFactors eqTable
  ceilLog2 lift verifyBatch)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Words the schedule fixes and the Keccak constants -/

/-- `BinTranscript::absorb_small`: one word per byte. -/
def absorbSmall (bytes : List Nat) : VM F Unit := bytes.forM fun b => absorbConst (BitVec.ofNat 64 b)

/-- `BinTranscript::absorb_header`: the length in bytes, then the bytes as little-endian
words, zero-padded. -/
def absorbHeader (s : String) : VM F Unit := do
  let bytes := s.toUTF8.toList
  absorbConst (BitVec.ofNat 64 bytes.length)
  for k in List.range ((bytes.length + 7) / 8) do
    let w := ((bytes.drop (8 * k)).take 8).zipIdx.foldl (fun acc (b, i) => acc + b.toNat * 2 ^ (8 * i)) 0
    absorbConst (BitVec.ofNat 64 w)

/-- `dsig_keccak_gkr::ROW_VARS`: the 2048 bit slots of a state, six bit variables and five
lane variables. -/
def rowVars : Nat := 11

/-- `dsig_field::keccak::RC`. -/
def rc (i : Nat) : Nat := (Dsig.Emit.MlDsa.keccakRC.getD i 0).toNat

/-- `dsig_field::keccak::RHO`, lane `x + 5 y`. -/
def rhoOff (i : Nat) : Nat := (Dsig.Emit.MlDsa.keccakRho.getD i 0).toNat

/-- `dsig_field::keccak::keccak_p` of the zero state: the last `rounds` rounds. -/
def keccakPZero (rounds : Nat) : Array UInt64 :=
  (Dsig.Emit.MlDsa.keccakRC.extract (24 - rounds) 24).foldl Dsig.Emit.MlDsa.keccakRound
    Dsig.Emit.MlDsa.zeroState

/-- `dsig_keccak_gkr::Variant` without the checkpointed one: `TurboShake12` (tag 1, rounds
`RC[12..24]`) or `Keccak24` (tag 2, `RC[0..24]`). -/
structure Variant where
  tag : Nat
  deriving Repr, Inhabited

def Variant.ok (v : Variant) : Bool := v.tag == 1 || v.tag == 2

/-- `Variant::gkr_rounds`. -/
def Variant.rounds (v : Variant) : Nat := if v.tag == 1 then 12 else 24

/-- `Variant::rc_index` of GKR layer `l` (`1 ..= rounds`). -/
def Variant.rcIndex (v : Variant) (l : Nat) : Nat := if v.tag == 1 then 12 + (l - 1) else l - 1

/-! ## Public scalars of a GKR layer -/

/-- `x + y`, `x + y + z` as one linear value. -/
def add3 (x y z : V) : VM F V := lin 0 [(x, 1), (y, 1), (z, 1)]

/-- `Σ_k c_k x^k` by Horner's rule (`layer::poly_eval_v`). -/
def horner (cs : List V) (x : V) : VM F V := do
  match cs.reverse with
  | [] => const 0
  | c :: rest => rest.foldlM (fun acc c => do add (← mul acc x) c) c

/-- `dsig_field::poly::mle_eval`: fold variable 0 first. -/
def mleEval (table point : List V) : VM F V := do
  let mut cur := table
  for r in point do
    let mut next := []
    for k in List.range (cur.length / 2) do
      let (a, b) := (cur.getD (2 * k) 0, cur.getD (2 * k + 1) 0)
      next := next ++ [← add a (← mul r (← add a b))]
    cur := next
  return cur.getD 0 0

/-- `layer::place_weights`: `e(unit_i)(s)` for the `pack` places, from `s^0 .. s^23`, and
their sum `κ`. -/
def placeWeights (s : V) (pack : Nat) : VM F (List V × V) := do
  let mut pw := [← const 1, s]
  for _ in List.range 22 do
    pw := pw ++ [← mul (pw.getD (pw.length - 1) 0) s]
  let mu ← (Dsig.Piop.KeccakRmfe.EMBED.take pack).mapM fun e =>
    sum ((List.range 24).filter (e.testBit ·) |>.map fun b => pw.getD b 0)
  return (mu, ← sum mu)

/-- The product polynomial projected as in `layer::verify_layer_with`: `Σ_c π_c U_c` with
`layer::projection`'s `π_c = Σ_{i : bit c of PROJECT[i]} μ_i`, summed by place:
`Σ_i μ_i Σ_{c ∈ PROJECT[i]} U_c`. -/
def projected (prodV mu : List V) : VM F V := do
  sum (← (mu.zip Dsig.Piop.KeccakRmfe.PROJECT).mapM fun (m, p) => do
    mul m (← sum (((List.range 47).filter (p.testBit ·)).map fun c => prodV.getD c 0)))

/-- `verifier::eq_prefix_1600`: `Σ_{j < 1600} eq(a, j) eq(b, j)` over 11 variables, split as
`[0, 1024) ∪ [1024, 1536) ∪ [1536, 1600)`. -/
def eqPrefix1600 (a b : List V) : VM F V := do
  let at_ := fun i => a.getD i 0
  let bt := fun i => b.getD i 0
  let p6 ← eqEval (a.take 6) (b.take 6)
  let p9 ← mul p6 (← eqEval ((a.drop 6).take 3) ((b.drop 6).take 3))
  let p10 ← mul p9 (← lin 1 [(at_ 9, 1), (bt 9, 1)])
  let a10 ← lin 1 [(at_ 10, 1)]
  let b10 ← lin 1 [(bt 10, 1)]
  let ab10 ← mul (at_ 10) (bt 10)
  let t0 ← mul (← mul a10 b10) p10
  let t1 ← mul (← mul ab10 (← mul (← lin 1 [(at_ 9, 1)]) (← lin 1 [(bt 9, 1)]))) p9
  let tail ← prod (← ([6, 7, 8].flatMap fun i => [(at_ i), (bt i)]).mapM fun x => lin 1 [(x, 1)])
  let t2 ← mul (← mul (← mul ab10 (← mul (at_ 9) (bt 9))) tail) p6
  add3 t0 t1 t2

/-- `verifier::top_iota_eval`: `Σ_{z ∈ rc} eq(j, z)` over the 11 row variables (`z < 64`). -/
def topIotaEval (j : List V) (rcv : Nat) : VM F V := do
  let high ← prod (← (j.drop 6).mapM fun x => lin 1 [(x, 1)])
  let terms ← ((List.range 64).filter (rcv.testBit ·)).mapM fun z => do prod (← eqIndexFactors (j.take 6) z)
  mul high (← sum terms)

/-- `wiring::rotations`: for every cyclic offset `t`, `Σ_z eq(u, z) eq(j, z + t)` over the six
bit variables, peeling the low bit from the top variable down. -/
def rotations (u j : List V) : VM F (List V) := do
  let mut a : Array V := #[← const 1]
  for (x, y) in (u.zip j).reverse do
    let n := a.size
    let carry ← mul x (← lin 1 [(y, 1)])
    let xy ← add x y
    let mut b : Array V := #[]
    for t in List.range n do
      let mix ← mul a[t]! xy
      let even ← add a[t]! mix
      -- With one entry, `a[t] + a[(t + 1) % n]` is zero and the carry term vanishes.
      let odd ← if n == 1 then pure mix else do add mix (← mul carry (← add a[t]! a[(t + 1) % n]!))
      b := (b.push even).push odd
    a := b
  return a.toList

/-- `wiring::project` folded with the layer's `β` as `verifier::Row::Folded` folds the three
`chi` sides (`a + β (b + β c)`): `pi` moves lane `(x, y)` to `(y, 2x + 3y)`, `chi` reads the
horizontal offsets 0, 1, 2, so lane `i = x + 5 y` weighs
`Σ_k β^k eq(j_≥6, 5 ((2x + 3y) mod 5) + (y - k) mod 5)`. Both weights of a folded row (`at` and
`shift`) are sums of its lanes against these 25 weights. -/
def laneWeights (j : List V) (beta : V) : VM F (List V) := do
  let eqJ ← eqTable (j.drop 6)
  let beta2 ← mul beta beta
  (List.range 25).mapM fun i => do
    let (x, y) := (i % 5, i / 5)
    let e := fun k => eqJ.getD (5 * ((2 * x + 3 * y) % 5) + (y + 5 - k) % 5) 0
    add3 (e 0) (← mul beta (e 1)) (← mul beta2 (e 2))

/-- `wiring::linear_sides` before its projection: the 25 lanes of `theta` and `rho` applied to
`eq(u)` at the bit point `jLow = j[..6]`, theta adding the previous column and the next column
rotated by one, rho shifting both by the lane's rotation. -/
def linearLanes (u jLow : List V) : VM F (List V) := do
  let w ← eqTable (u.drop 6)
  let r ← rotations (u.take 6) jLow
  let c ← (List.range 5).mapM fun x => sum ((List.range 5).map fun y => w.getD (x + 5 * y) 0)
  (List.range 25).mapM fun i => do
    let t := rhoOff i
    let a ← mul (← add (w.getD i 0) (c.getD ((i + 4) % 5) 0)) (r.getD t 0)
    let b ← mul (c.getD ((i + 1) % 5) 0) (r.getD ((t + 1) % 64) 0)
    add a b

/-- `wiring::round_sides` before its projection: the round constant `rcv`, injected in lane
`(0, 0)` and spread by `theta` to columns 1 and 4 (the latter rotated by one), at the bit point
`jLow`; only those lanes are not zero. -/
def roundLanes (jLow : List V) (rcv : Nat) : VM F (List (Nat × V)) := do
  let z ← eqTable jLow
  let ks := [0, 1, 3, 7, 15, 31, 63].filter (rcv.testBit ·)
  ((List.range 25).filter fun i => i == 0 || i % 5 == 1 || i % 5 == 4).mapM fun i => do
    let t := rhoOff i + (if i % 5 == 4 then 1 else 0)
    return (i, ← sum (ks.map fun k => z.getD ((k + t) % 64) 0))

/-- `verifier::eq_prefix_1600` for an 8-variable digest point (`a_8 = a_9 = a_10 = 0`): `Σ_{j < 256} eq(a, j) eq(b, j) = eq(a[0..8], b[0..8]) (1+b_8)(1+b_9)(1+b_10)`
for an 8-variable digest point `a` and an 11-variable row point `b`. -/
def eqPrefix256 (a8 b : List V) : VM F V := do
  let p8 ← eqEval a8 (b.take 8)
  let tail ← prod (← (b.drop 8).mapM fun x => lin 1 [(x, 1)])
  mul p8 tail

/-- `verifier::top_iota_eval` for an 8-variable digest point (`j_8 = j_9 = j_10 = 0`):
`(1 + j_6)(1 + j_7) Σ_{z ∈ rc} eq(j[0..6], z)`. -/
def topIotaEval256 (j8 : List V) (rcv : Nat) : VM F V := do
  let high ← prod (← (j8.drop 6).mapM fun x => lin 1 [(x, 1)])
  let terms ← ((List.range 64).filter (rcv.testBit ·)).mapM fun z => do prod (← eqIndexFactors (j8.take 6) z)
  mul high (← sum terms)

/-- `verifier::Row`: the public weights of a claim's positions, before any `chi` reduction
(`top`, the row part of the first point; `top256`, the 8-variable digest-only first point) and
after one (`folded`: the previous layer's position point's bit part `jLow` and the lane weights
`laneWeights j β`). -/
inductive Row where
  | top (j : List V)
  | top256 (j8 : List V)
  | folded (jLow : List V) (w : List V)

/-- `Row::at`: the weight at the position point `u`. -/
def Row.at : Row → List V → VM F V
  | .top j, u => eqPrefix1600 j u
  | .top256 j8, u => eqPrefix256 j8 u
  | .folded jLow w, u => do dot (← linearLanes u jLow) w

/-- `Row::shift`: the weight of the round constant `rcv`. -/
def Row.shift : Row → Nat → VM F V
  | .top j, rcv => topIotaEval j rcv
  | .top256 j8, rcv => topIotaEval256 j8 rcv
  | .folded jLow w, rcv => do sum (← (← roundLanes jLow rcv).mapM fun (i, v) => mul v (w.getD i 0))

/-! ## The GKR -/

/-- `layer::Shape::new` without midpoints: `packVars = min(4, log)` places per pack, the
other instance variables select the pack. A packed proof never has the identity shape. -/
structure GkrShape where
  packVars : Nat
  yVars : Nat

def GkrShape.new (log : Nat) : GkrShape := { packVars := min log 4, yVars := log - min log 4 }

/-- `layer::verify_layer_with`: the claim `claimV` (its `iota` already removed) on the layer's
output with place weights `muIn` and pack point `point`, and the row weights `row`. Returns
the claim on the layer's input: its value, place weights, pack point, position point and `β`. -/
def layer (sh : GkrShape) (claimV : V) (muIn point : List V) (row : Row) :
    VM F (V × List V × List V × List V × V) := do
  -- 2. The product polynomial meets the claim.
  let prodV ← recv 47
  assertZero (← add (← projected prodV muIn) claimV)
  let s ← challenge
  let (mu, kappa) ← placeWeights s (2 ^ sh.packVars)
  let mut value ← horner prodV s
  -- 4. The packs: `(c1, c2)` with `c0 = claim + r (c1 + c2)`.
  let mut rhoY := []
  for r in point.take sh.yVars do
    let cv ← recv 2
    let x ← challenge
    let (c1, c2) := (cv.getD 0 0, cv.getD 1 0)
    let c0 ← add value (← mul (← add c1 c2) r)
    value ← add3 c0 (← mul c1 x) (← mul c2 (← mul x x))
    rhoY := rhoY ++ [x]
  -- 5. The positions: `(c0, c2, c3)` with `c1 = claim + c2 + c3`.
  let mut rhoX := []
  for _ in List.range rowVars do
    let cv ← recv 3
    let x ← challenge
    let (c0, c2, c3) := (cv.getD 0 0, cv.getD 1 0, cv.getD 2 0)
    let c1 ← add3 value c2 c3
    value ← add c0 (← mul x (← add c1 (← mul x (← add c2 (← mul x c3)))))
    rhoX := rhoX ++ [x]
  let wAt ← row.at rhoX
  let tv ← recv 3
  let (t0, t1, t2) := (tv.getD 0 0, tv.getD 1 0, tv.getD 2 0)
  let prod12 ← mul (← add t1 kappa) t2
  assertZero (← add value (← mul (← add (← mul t0 kappa) prod12) wAt))
  -- 6. Batching.
  let beta ← challenge
  let next ← add t0 (← mul beta (← add t1 (← mul beta t2)))
  return (next, mu, rhoY, rhoX, beta)

/-- The registers a row's weights are read from. -/
def Row.values : Row → List V
  | .top j => j
  | .top256 j8 => j8
  | .folded jLow w => jLow ++ w

/-- A layer and the row weights it leaves for the next (`laneWeights`), one structured operation: every layer after the first has
the same steps, on its own words. Returns the claim, the place weights, the pack point, and the next row's bit point and lanes. -/
def layerBody (sh : GkrShape) (claimV : V) (muIn point : List V) (row : Row) :
    VM F (V × List V × List V × List V × List V) :=
  marked .body [] (claimV :: muIn ++ point.take sh.yVars ++ row.values)
    (fun (next, mu, rhoY, jLow, w) => next :: mu ++ rhoY ++ jLow ++ w) do
      let (next, mu, rhoY, rhoX, beta) ← layer sh claimV muIn point row
      return (next, mu, rhoY, rhoX.take 6, ← laneWeights rhoX beta)

/-- `dsig_keccak_gkr::verify_with_r0` in `Mode::Packed` starting from an arbitrary initial `Row`
and instance point `rInst` (`log` values): shared by full-state `gkr` and digest-only `gkrIo`. -/
def gkrFrom (v : Variant) (log : Nat) (initRow : Row) (rInst : List V) : VM F (V × List V × V) := do
  let sh := GkrShape.new log
  let topV ← recv1
  let mut row : Row := initRow
  let mut mu ← eqTable (rInst.take sh.packVars)
  let mut point := rInst.drop sh.packVars
  let mut claim := topV
  for i in List.range v.rounds do
    let l := v.rounds - i
    -- `mix_iota` with one round constant: `κ_μ` times the row's weight of the constant.
    let shift ← mul (← sum mu) (← row.shift (rc (v.rcIndex l)))
    let (next, mu', rhoY, jLow, w) ← layerBody sh (← add claim shift) mu point row
    row := .folded jLow w
    mu := mu'
    point := rhoY
    claim := next
  -- `verify_inputs_with`: rounds `(c0, c2)` of `v' = c0 + x (v + c2) + x^2 c2`.
  let mut rho := []
  for _ in List.range (rowVars + sh.packVars) do
    let cv ← recv 2
    let x ← challenge
    let (c0, c2) := (cv.getD 0 0, cv.getD 1 0)
    claim ← add c0 (← mul x (← add (← add claim c2) (← mul x c2)))
    rho := rho ++ [x]
  let below ← recv1
  let wAt ← row.at (rho.take rowVars)
  let muAt ← mleEval mu (rho.drop rowVars)
  assertZero (← add claim (← mul below (← mul wAt muAt)))
  return (topV, rho ++ point, below)

/-- `dsig_keccak_gkr::verify_with_r0` in `Mode::Packed` for `2^log` instances of a variant
without midpoints, from the drawn point `r0` (`11 + log` values): the `Output` claim's value
(at `r0`), and the `Input` claim's point and value. -/
def gkr (v : Variant) (log : Nat) (r0 : List V) : VM F (V × List V × V) :=
  gkrFrom v log (.top (r0.take rowVars)) (r0.drop rowVars)

/-- `bind_params` and the draw of `r0` (`bind_and_draw_r0`) under the boundary statement `stmt`. -/
def bindAndDraw (v : Variant) (log : Nat) (stmt : String) : VM F (List V) := do
  absorbSmall [v.tag, log]
  absorbHeader stmt
  challenges (rowVars + log)

/-! ## Claims -/

/-- `eq(hi, w)` for each word `w` (`dsig_field::poly::eq_at_index`), one product per distinct
word, or the `eq` table of `hi` when that is cheaper. -/
def wordEqs (hi : List V) (words : List Nat) : VM F (List V) := do
  let used := words.eraseDups
  let wordEq : List (Nat × V) ←
    if used.length * hi.length ≤ 2 ^ (hi.length + 1) then
      TransparentLinks.wordProducts hi used
    else do
      let table ← eqTable hi
      pure (used.map fun w => (w, table.getD w 0))
  return words.map fun w => (wordEq.lookup w).getD 0

/-- `low · eq(hi, w)` for each word `w`: the weight of a point `(low bits, w)`. -/
def wordWeights (low : V) (hi : List V) (words : List Nat) : VM F (List V) := do
  let eqs ← wordEqs hi words
  marked .scale [] (low :: eqs) id (eqs.mapM (mul low))

/-- The claim on segment `s` at the segment point `pt` with value `value`, as the exports
stream holds it: `Layout::lift`'s table point (`pt`, then the bits of `s.sel` as the
coordinates of the other `bitVars - s.vars` variables), then the value. The selector
coordinates are constants the closing step checks (`TransparentClosing.claimPoint`); this
program passes them unread (`skipExport`), so runs that differ only in their segment's
selector build equal programs. -/
def exportLifted (bitVars : Nat) (s : Seg) (pt : List V) (value : V) : VM F Unit := do
  «export» pt
  for i in List.range (bitVars - s.vars) do
    skipExport (s.sel.testBit i)
  export1 value

/-! ## `sponge`: `KeccakSponge1BlockCo` -/

/-- `keccak::KeccakSponge1BlockCo` on segment `seg` (index `segIndex` in the layout) of
`2^(seg.vars - 12)` instances. -/
structure Sponge where
  bitVars : Nat
  segIndex : Nat
  seg : Seg
  variant : Variant
  msgBytes : Nat
  domainByte : Nat
  deriving Repr, Inhabited

def Sponge.log (S : Sponge) : Nat := S.seg.vars - rowVars - 1

/-- `KeccakSponge1BlockCo::pad_bit`: the domain byte at byte `msg_bytes`, `0x80` at byte 135. -/
def Sponge.padBit (S : Sponge) (b : Nat) : Bool :=
  let byte := b / 8
  let v := (if byte == S.msgBytes then S.domainByte else 0) ^^^ (if byte == 135 then 0x80 else 0)
  v.testBit (b % 8)

/-- What `KeccakSponge1BlockCo::new` and `KeccakCo::claims` require of the shape. -/
def Sponge.ok (S : Sponge) : Bool :=
  S.variant.ok && S.msgBytes < 136 && 1 ≤ S.domainByte && S.domainByte ≤ 0x7F
    && rowVars + 1 ≤ S.seg.vars && S.seg.vars ≤ S.bitVars && S.log ≤ 40
    && S.seg.sel < 2 ^ (S.bitVars - S.seg.vars)

/-- `Σ_{b ∈ [lo, 2^n)} eq(τ, b) eq(ρ, b)` over `n = τ.length` variables: with
`g_i(0) = (1 + τ_i)(1 + ρ_i)`, `g_i(1) = τ_i ρ_i` and `g_i(0) + g_i(1) = 1 + τ_i + ρ_i`, the
whole cube plus each block `[lo with bit k cleared and the bits below free]` below `lo`. -/
def eqDotFrom (tau rho : List V) (lo : Nat) : VM F V := do
  let n := tau.length
  let both ← (tau.zip rho).mapM fun (t, r) => lin 1 [(t, 1), (r, 1)]
  let g1 ← (tau.zip rho).mapM fun (t, r) => mul t r
  let g0 ← (both.zip g1).mapM fun (s, p) => add s p
  let mut terms := [← prod both]
  for k in List.range n do
    if lo.testBit k then
      let above := ((List.range n).filter (· > k)).map fun i => if lo.testBit i then g1.getD i 0 else g0.getD i 0
      terms := terms ++ [← prod (above ++ [g0.getD k 0] ++ both.take k)]
  sum terms

/-- `KeccakSponge1BlockCo::verify` after the run's counter word: the GKR (`KeccakCo::verify`
with the statement `dsig-spine/keccak`), then the pad check. Exports the `Output`, `Input` and
pad claims. -/
def verifySponge (S : Sponge) : VM F Unit := do
  let r0 ← bindAndDraw S.variant S.log SemVmLabels.keccakStatement
  let (outV, inPt, inV) ← gkr S.variant S.log r0
  let one ← const 1
  let zero_ ← const 0
  -- `bind_pad`. The segment's index is pinned: equal runs on other segments share the program.
  absorbSmall [S.variant.tag, S.msgBytes, S.domainByte]
  absorbPinned (BitVec.ofNat 64 S.segIndex)
  let tauB ← challenges rowVars
  let tauI ← challenges S.log
  -- `pad_target`: `Σ_{b ≥ 8 msg_bytes, pad(b)} eq(τ_b, b)`.
  let padBits := ((List.range (2 ^ rowVars)).filter fun b => 8 * S.msgBytes ≤ b && S.padBit b)
  let target ← sum (← padBits.mapM fun b => do prod (← eqIndexFactors tauB b))
  let (bound, reduced) ← verifyRounds target (rowVars + S.log) 2
  let padV ← recv1
  -- Bound instances first, then positions; the claim's point is positions first.
  let (rhoI, rhoB) := (bound.take S.log, bound.drop S.log)
  let weight ← mul (← eqEval tauI rhoI) (← eqDotFrom tauB rhoB (8 * S.msgBytes))
  assertEq reduced (← mul weight padV)
  -- `KeccakCo::lift_claims` of the GKR's claims (the `Output` half at `r0`, the `Input` half at
  -- the reduction's point), then `pad_claim`: `Layout::lift_sub(seg, ρ, 0)`, the `Input` half.
  for (pt, value) in [(r0 ++ [one], outV), (inPt ++ [zero_], inV), (rhoB ++ rhoI ++ [zero_], padV)] do
    exportLifted S.bitVars S.seg pt value

/-- The parameters of a `sponge` run, as `KeccakSponge1BlockCo::transparent_shape` writes them:
`bit_vars seg_index seg_vars seg_sel variant_tag msg_bytes domain_byte`. -/
def parseSponge : List Nat → Option Sponge
  | [bitVars, segIndex, vars, sel, tag, msgBytes, domainByte] =>
    let S : Sponge := { bitVars, segIndex, seg := { vars, sel }, variant := { tag }, msgBytes, domainByte }
    if S.ok then some S else none
  | _ => none

def spongeFamily (ps : List Nat) : Option (VM F Unit) := (parseSponge ps).map verifySponge

/-! ## `sponge_io`: `KeccakSpongeIoCo` (I/O-only 64-byte -> 32-byte sponge) -/

/-- `dsig_slab::keccak::IO_SLOT_VARS`: 16-word instance slot (words `0..8` input, `8..12` digest). -/
def ioSlotVars : Nat := 10

/-- `keccak::KeccakSpongeIoCo` on segment `seg` (index `segIndex` in the layout) of
`2^(seg.vars - 10)` instances. -/
structure SpongeIo where
  bitVars : Nat
  segIndex : Nat
  seg : Seg
  variant : Variant
  domainByte : Nat
  deriving Repr, Inhabited

def SpongeIo.log (S : SpongeIo) : Nat := S.seg.vars - ioSlotVars

/-- What `KeccakSpongeIoCo::new` and `check_layout` require of the shape. -/
def SpongeIo.ok (S : SpongeIo) : Bool :=
  S.variant.ok && 1 ≤ S.domainByte && S.domainByte ≤ 0x7F
    && ioSlotVars ≤ S.seg.vars && S.seg.vars ≤ S.bitVars && S.log ≤ 40
    && S.seg.sel < 2 ^ (S.bitVars - S.seg.vars)

/-- `KeccakSpongeIoCo::pad_eval`: `Σ_{512 ≤ b < 1600, pad(b)} eq(rowPt, b)` for a 64-byte message
with `dom` at byte 64 (word 8, bits `0..7`) and `0x80` at byte 135 (word 16, bit 63). -/
def padEvalIo (dom : Nat) (rowPt : List V) : VM F V := do
  let rB := rowPt.take 6
  let rW := rowPt.drop 6
  let wLow0 ← prod (← (rW.take 3).mapM fun x => lin 1 [(x, 1)])
  let w3 := rW.getD 3 0
  let w4 := rW.getD 4 0
  let notW3 ← lin 1 [(w3, 1)]
  let notW4 ← lin 1 [(w4, 1)]
  let eqW8 ← mul wLow0 (← mul w3 notW4)
  let bHi0 ← prod (← (rB.drop 3).mapM fun x => lin 1 [(x, 1)])
  let eqB3 ← eqTable (rB.take 3)
  let domSum ← sum (((List.range 8).filter (dom.testBit ·)).map fun k => eqB3.getD k 0)
  let termDom ← mul (← mul eqW8 bHi0) domSum
  let eqW16 ← mul wLow0 (← mul notW3 w4)
  let eqB63 ← prod rB
  add termDom (← mul eqW16 eqB63)

/-- `KeccakSpongeIoCo::verify` after the run's counter word: binds `[tag, log, dom]` and pinned
`segIndex`, draws 8 digest-row + `log` instance coordinates, runs the digest-only GKR, receives
the committed input-prefix evaluation `inMsgV`, checks `inV = (1 + w3)(1 + w4) inMsgV + pad`, and
exports the Output and Input claims on the `10 + log` segment. -/
def verifySpongeIo (S : SpongeIo) : VM F Unit := do
  absorbSmall [S.variant.tag, S.log, S.domainByte]
  absorbPinned (BitVec.ofNat 64 S.segIndex)
  let rOut ← challenges 8
  let rInst ← challenges S.log
  let (outV, inPt, inV) ← gkrFrom S.variant S.log (.top256 rOut) rInst
  let inMsgV ← recv1
  let denom ← mul (← lin 1 [(inPt.getD 9 0, 1)]) (← lin 1 [(inPt.getD 10 0, 1)])
  let pad ← padEvalIo S.domainByte (inPt.take rowVars)
  assertEq inV (← add (← mul denom inMsgV) pad)
  let zero_ ← const 0
  let one ← const 1
  for (pt, value) in [(rOut ++ [zero_, one] ++ rInst, outV), (inPt.take 9 ++ [zero_] ++ inPt.drop rowVars, inMsgV)] do
    exportLifted S.bitVars S.seg pt value

/-- Parameters of a `sponge_io` run (`KeccakSpongeIoCo::transparent_shape`):
`bit_vars seg_index seg_vars seg_sel variant_tag domain_byte`. -/
def parseSpongeIo : List Nat → Option SpongeIo
  | [bitVars, segIndex, vars, sel, tag, domainByte] =>
    let S : SpongeIo := { bitVars, segIndex, seg := { vars, sel }, variant := { tag }, domainByte }
    if S.ok then some S else none
  | _ => none

def spongeIoFamily (ps : List Nat) : Option (VM F Unit) := (parseSpongeIo ps).map verifySpongeIo

/-! ## `perm`: `KeccakInPlaceCo` -/

/-- `keccak_in_place::PermHost`: `2^laneVars` lanes of `2^strideVars` bits, each port 25 input
and 25 output words of a lane. -/
structure PermHost where
  seg : Seg
  laneVars : Nat
  strideVars : Nat
  ports : List (List Nat × List Nat)
  deriving Repr, Inhabited

/-- `KeccakInPlaceCo` bound, without midpoints, one batch per boundary and host. -/
structure Perm where
  bitVars : Nat
  variant : Variant
  hosts : List PermHost
  deriving Repr, Inhabited

/-- `KeccakInPlaceCo::blocks`: `(host, port, offset)` placed by decreasing lane variables (ties
in order), and the instance variables. -/
def Perm.blocks (P : Perm) : List (Nat × Nat × Nat) × Nat :=
  let lv := fun h => (P.hosts.getD h default).laneVars
  let bs := (P.hosts.zipIdx.flatMap fun (h, hi) => (List.range h.ports.length).map fun p => (hi, p)).mergeSort
    fun a b => lv b.1 ≤ lv a.1
  let (off, out) := bs.foldl (fun (acc : Nat × List (Nat × Nat × Nat)) (h, p) =>
    (acc.1 + 2 ^ lv h, acc.2 ++ [(h, p, acc.1)])) (0, [])
  (out, ceilLog2 off)

/-- What `KeccakInPlaceCo::check` requires of the shape. -/
def Perm.ok (P : Perm) : Bool :=
  P.variant.ok && !P.hosts.isEmpty && P.blocks.2 ≤ 40
    && P.hosts.all fun h =>
      6 ≤ h.strideVars && h.seg.vars == h.laneVars + h.strideVars && h.seg.vars ≤ P.bitVars
        && h.seg.sel < 2 ^ (P.bitVars - h.seg.vars) && !h.ports.isEmpty
        && h.ports.all fun (i, o) =>
          i.length == 25 && o.length == 25 && (i ++ o).all (· < 2 ^ (h.strideVars - 6))

/-- `KeccakInPlaceCo::pad_term` of the `Output` boundary: `(1 + Σ_b w_b) Z~(r_b, r_w)` with
`Z = Keccak-p(0)` and `eqW` the `eq` table of `r_w`. -/
def padTerm (v : Variant) (rB eqW : List V) (total : V) : VM F V := do
  let z := keccakPZero v.rounds
  let eqB ← eqTable rB
  let mut terms := []
  for w in List.range 25 do
    let bits := (List.range 64).filter fun i => (z.getD w 0).toNat.testBit i
    if !bits.isEmpty then
      terms := terms ++ [← mul (eqW.getD w 0) (← sum (bits.map fun i => eqB.getD i 0))]
  mul (← lin 1 [(total, 1)]) (← sum terms)

/-- `KeccakInPlaceCo::verify_in` after the run's counter word: the GKR (statement
`dsig-spine/keccak-in-place`), then per boundary the hosts' gathered values and one batch per
host (`verify_boundaries_in`). Exports one claim per boundary and host. -/
def verifyPerm (P : Perm) : VM F Unit := do
  let (blocks, n) := P.blocks
  let r0 ← bindAndDraw P.variant n SemVmLabels.keccakInPlaceStatement
  let (outV, inPt, inV) ← gkr P.variant n r0
  let mut claims := []
  for (output, pt, value) in [(true, r0, outV), (false, inPt, inV)] do
    let (rB, rW, rI) := (pt.take 6, (pt.drop 6).take 5, pt.drop rowVars)
    let eqW ← eqTable rW
    -- `block_weights`: `w_{h, p} = eq(r_i[lv_h..], off >> lv_h)`.
    let mut weights : List ((Nat × Nat) × V) := []
    for (h, p, off) in blocks do
      let lv := (P.hosts.getD h default).laneVars
      weights := weights ++ [((h, p), ← prod (← eqIndexFactors (rI.drop lv) (off >>> lv)))]
    let hv ← recv P.hosts.length
    let pad ← if output then padTerm P.variant rB eqW (← sum (weights.map (·.2))) else const 0
    assertZero (← sum (pad :: hv ++ [value]))
    let ws := weights
    for (h, k) in P.hosts.zipIdx do
      let g : SegClaims F :=
        { seg := h.seg, lo := h.strideVars, shared := rI.take h.laneVars, values := [hv.getD k 0],
          -- `BilinearGather::eval`: `eq(r_b, x_<6) Σ_p w_p Σ_j eq(r_w, j) eq(x_≥6, word(p, j))`.
          weights := fun x => do
            let words := h.ports.map fun (i, o) => if output then o else i
            let eqWord ← wordEqs (x.drop 6) words.flatten
            let mut rows := []
            for p in List.range h.ports.length do
              let inner ← dot ((eqWord.drop (25 * p)).take 25) (eqW.take 25)
              rows := rows ++ [← mul ((ws.lookup (k, p)).getD 0) inner]
            return [← mul (← eqEval rB (x.take 6)) (← sum rows)] }
      claims := claims ++ [← verifyBatch P.bitVars g]
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- The parameters of a `perm` run, as `KeccakInPlaceCo::transparent_shape` writes them:

```text
bit_vars variant_tag hosts
  per host:  seg_vars seg_sel lane_vars stride_vars ports
    per port:  in_word x 25, out_word x 25
```
-/
def perm : Parse Perm := do
  let bitVars ← nat
  let tag ← nat
  let hosts ← many (← nat) do
    let s ← seg
    let laneVars ← nat
    let strideVars ← nat
    let ports ← many (← nat) do
      let i ← many 25 nat
      let o ← many 25 nat
      pure (i, o)
    pure { seg := s, laneVars, strideVars, ports : PermHost }
  pure { bitVars, variant := { tag }, hosts }

def parsePerm (ps : List Nat) : Option Perm :=
  match perm.run ps with
  | some (P, []) => if P.ok then some P else none
  | _ => none

def permFamily (ps : List Nat) : Option (VM F Unit) := (parsePerm ps).map verifyPerm

/-! ## `aligned_link`: `AlignedLinkCo` -/

/-- `aligned_link::AlignedPort`: value words of a lane, and the companion part (entry variables
the host's lane variables) whose columns they equal. -/
structure AlignedPort where
  valWords : List Nat
  target : Seg
  slotVars : Nat
  columns : List Nat
  deriving Repr, Inhabited

structure AlignedHost where
  seg : Seg
  laneVars : Nat
  strideVars : Nat
  ports : List AlignedPort
  deriving Repr, Inhabited

/-- `AlignedLinkCo`, bound. -/
structure Aligned where
  bitVars : Nat
  hosts : List AlignedHost
  deriving Repr, Inhabited

/-- What `AlignedLinkCo::check` (and `target_part_fits`) require of the shape. -/
def Aligned.ok (A : Aligned) : Bool :=
  let segOk := fun (s : Seg) => s.vars ≤ A.bitVars && s.sel < 2 ^ (A.bitVars - s.vars)
  !A.hosts.isEmpty && A.hosts.all fun h =>
    segOk h.seg && 6 ≤ h.strideVars && h.laneVars ≤ 32 && h.seg.vars == h.laneVars + h.strideVars
      && !h.ports.isEmpty && h.ports.all fun p =>
        segOk p.target && !p.valWords.isEmpty && p.valWords.all (· < 2 ^ (h.strideVars - 6))
          && p.columns.length == p.valWords.length && 6 ≤ p.slotVars
          && p.slotVars + h.laneVars ≤ p.target.vars
          && p.columns.all fun base =>
            base % 64 == 0 && base < 2 ^ p.target.vars && base % 2 ^ p.slotVars + 64 ≤ 2 ^ p.slotVars
              && (base / 2 ^ p.slotVars) % 2 ^ h.laneVars == 0

/-- `TargetPart::column_point` past the bit variables, as a word index over the variables from
6 on: the column's word in the slot, then its bits above the entries. -/
def columnWord (slotVars entryVars base : Nat) : Nat :=
  base % 2 ^ slotVars / 64 + base / 2 ^ (slotVars + entryVars) * 2 ^ (slotVars - 6)

/-- `AlignedLinkCo::verify_in` after the run's counter word. Exports per host the host's claim
and then one claim per port on its companion. -/
def verifyAligned (A : Aligned) : VM F Unit := do
  -- `bind` of a bound link absorbs nothing.
  let tauB ← challenges 6
  let rhos ← A.hosts.mapM fun h => challenges h.laneVars
  let mut claims := []
  for (h, rho) in A.hosts.zip rhos do
    let hv ← recv (h.ports.map (·.valWords.length)).sum
    -- `seg_claims`: on the host at `(τ_b, word, ρ)`, on each companion at `(τ_b, column, ρ)`.
    let host : SegClaims F :=
      { seg := h.seg, lo := h.strideVars, shared := rho, values := hv,
        weights := fun x => do
          wordWeights (← prod (← eqFactors tauB (x.take 6))) (x.drop 6) (h.ports.flatMap (·.valWords))
        runs := wordRuns 0 0 hv.length (h.ports.flatMap (·.valWords)) tauB }
    claims := claims ++ [← verifyBatch A.bitVars host]
    let mut i := 0
    for p in h.ports do
      let target : SegClaims F :=
        { seg := p.target, lo := p.slotVars, shared := rho, values := (hv.drop i).take p.valWords.length,
          weights := fun x => do
            wordWeights (← prod (← eqFactors tauB (x.take 6))) (x.drop 6)
              (p.columns.map (columnWord p.slotVars h.laneVars))
          runs := wordRuns 0 0 p.columns.length (p.columns.map (columnWord p.slotVars h.laneVars)) tauB }
      claims := claims ++ [← verifyBatch A.bitVars target]
      i := i + p.valWords.length
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- The parameters of an `aligned_link` run, as `AlignedLinkCo::transparent_shape` writes them:

```text
bit_vars hosts
  per host:  seg_vars seg_sel lane_vars stride_vars ports
    per port:  columns val_word.. target_seg_vars target_seg_sel slot_vars column..
```
-/
def aligned : Parse Aligned := do
  let bitVars ← nat
  let hosts ← many (← nat) do
    let s ← seg
    let laneVars ← nat
    let strideVars ← nat
    let ports ← many (← nat) do
      let k ← nat
      let valWords ← many k nat
      let target ← seg
      let slotVars ← nat
      let columns ← many k nat
      pure { valWords, target, slotVars, columns : AlignedPort }
    pure { seg := s, laneVars, strideVars, ports : AlignedHost }
  pure { bitVars, hosts }

def parseAligned (ps : List Nat) : Option Aligned :=
  match aligned.run ps with
  | some (A, []) => if A.ok then some A else none
  | _ => none

def alignedFamily (ps : List Nat) : Option (VM F Unit) := (parseAligned ps).map verifyAligned

-- `Keccak-f[1600]` of the zero state begins with `0xf1258f7940e1dde7` (FIPS 202).
#guard (keccakPZero 24).getD 0 0 == 0xf1258f7940e1dde7

end PanZk.Zkvm.TransparentHash
