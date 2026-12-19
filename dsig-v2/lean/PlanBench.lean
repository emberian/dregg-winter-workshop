import Dsig.Compiler.SlabPlanC
import Dsig.Verifier.StructSum
import Dsig.BinField.BinExt

/-!
`slab-plan-bench`: the plan protocol's key (`SlabPlan.planKey`) against its compiled form
(`SlabPlanC.planKeyC`, proved equal: `planKeyC_eq`) on synthetic plans of two shapes.

* `census`: the recorded Ethereum block's shape (`rewriting/plan-census/REPORT.md`): `t`
  templates of 30 to 40 AND rows of three terms (about 105 terms), 14 to 22 slot words of which
  two are outputs, 0 to 3 input ports (mean 1.29), a multiplication row in half of them;
  instances choose a template with a skew to low ids; each input port is linked to an output of
  one of the previous 64 instances (7 in 10) or to one of 3,000 constants.
* `fib`: the RISC-V fib guest's shape: 2 templates (8 inputs, 8 outputs, one call of a 2,000
  byte program, no rows), instances alternating, each instance's inputs the previous one's
  outputs.

`slab-plan-bench <census|fib> <instances> <templates> <spec|fast|both|check> <seed>` builds the
plan, computes the key (`spec`: `planKey`; `fast`: `planKeyC`, under both layouts; `both`;
`check`: also compares them) and prints the counts and the wall time of each computation. Peak
memory is the caller's (`/usr/bin/time -l`), one implementation per process.
-/

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabPlan Dsig.Compiler.SlabPlanC
open Dsig.Compiler.SlabKey (Word Key CallForm)

namespace PlanBench

/-- A 64-bit mixer (splitmix64's finaliser). -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def rnd (seed : UInt64) (a b : Nat) : Nat :=
  (mix (seed ^^^ mix (a.toUInt64 * 0x100000001b3 + b.toUInt64))).toNat

/-- A census-shaped template: `nin` inputs, `s` slot words (the first two its outputs), 30 to 40
rows `w_x = w_y ^ w_z`, and a multiplication row on slot words when `id` is even. -/
def censusTmpl (seed : UInt64) (id : Nat) : Tmpl :=
  let nin := #[0, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 3, 1, 1][rnd seed id 0 % 14]!
  let s := 14 + rnd seed id 1 % 9
  let n := nin + s
  let nrows := 30 + rnd seed id 2 % 11
  let rows := (List.range nrows).map fun r =>
    SlabAndRow.eqLin (SlabLin.word (rnd seed id (10 + 3 * r) % n))
      ((SlabLin.word (rnd seed id (11 + 3 * r) % n)).xor (SlabLin.word (rnd seed id (12 + 3 * r) % n)))
  let muls := if id % 2 == 0 then
      [⟨SlabLin.word (nin + 2), SlabLin.word (nin + 3), SlabLin.word (nin + 4), SlabLin.word (nin + 5)⟩]
    else []
  ⟨⟨{ numWords := n, pubIoWords := List.range nin ++ [nin, nin + 1], andRows := rows, mulRows := muls }, []⟩,
   nin⟩

def censusPlan (seed : UInt64) (ninst ntm : Nat) : Array Tmpl × List (Inst Nat) :=
  let tms := (Array.range ntm).map (censusTmpl seed)
  let pool := (Array.range 3000).map fun c => (rnd seed 7 c).toUInt64.toBitVec
  let insts := (List.range ninst).map fun k =>
    let x := rnd seed 1000003 k % ntm
    let t := x * x / ntm
    let nin := (tms[t]!).nin
    let links := (List.range nin).map fun p =>
      if k > 0 && rnd seed (k + 2000003) p % 10 < 7 then
        AVal.out (k - 1 - rnd seed (k + 3000003) p % (min k 64)) (rnd seed (k + 4000003) p % 2)
      else AVal.const (pool[rnd seed (k + 5000003) p % 3000]!)
    ⟨t, links, []⟩
  (tms, insts)

/-- A fib-guest-shaped template: 8 inputs, 8 outputs, one call of a 2,000-byte program. -/
def fibTmpl (id : Nat) : Tmpl :=
  ⟨⟨{ numWords := 16, pubIoWords := List.range 16, andRows := [] },
    [⟨"arx", (List.range 2000).map fun i => (i * 31 + id * 7).toUInt8, 8, 8,
      [Family.one (List.range 8) ((List.range 8).map (8 + ·))]⟩]⟩, 8⟩

def fibPlan (ninst : Nat) : Array Tmpl × List (Inst Nat) :=
  let tms := #[fibTmpl 0, fibTmpl 1]
  let insts := (List.range ninst).map fun k =>
    let links := (List.range 8).map fun q =>
      if k == 0 then AVal.const (BitVec.ofNat 64 q) else AVal.out (k - 1) q
    ⟨k % 2, links, []⟩
  (tms, insts)

/-! ## Counts of a key -/

open Dsig.Compiler.SlabPlanWeight (rowsTerms projCost)

def affine : BlockRef → Bool
  | .affine _ _ => true
  | .index => false

/-- Counts that answer what the key costs: words, flat rows and their terms with the
multiplication rows' projection terms (what the closed form reads per instance), blocks, their
template terms (read once each), the blocks' strided instance sums (one per affine code) and the
blocks of a layout that could share one instance sum per block. -/
structure Counts where
  words : Nat
  flatRows : Nat
  flatTerms : Nat
  mulRows : Nat
  blocks : Nat
  blockInstances : Nat
  blockTerms : Nat
  strided : Nat
  rangeSums : Nat
  rangeProducts : Nat
  ssEqs : Nat
  ssAutomata : Nat
  ssMuls : Nat
  callFamilies : Nat
  deriving Repr

/-- `⌈log2 c⌉` (0 for `c ≤ 1`). -/
def clog2 (c : Nat) : Nat := if c ≤ 1 then 0 else Nat.log2 (c - 1) + 1

/-- The distinct strides of a block's affine codes: the pieces of its slot when the strides are
powers of two and the pieces aligned (one range sum each once the closed form shares it). -/
def strides (b : UniformRowBlock) : List Nat :=
  (b.refs.filterMap fun r => match r with | .affine _ s => some s | .index => none).eraseDups

/-- What `StructSum.eval` of a block's `blockTerm` takes (`StructSum.calls`), split, for
every code, at the exponent of the block's largest power-of-two stride dividing every affine
stride (0 when none): for `Layout.exact` most strides are not powers of two and each code is its
own instance sum. -/
def blockCalls (lr lρ : Nat) (b : UniformRowBlock) : Dsig.Verifier.StructSum.Calls :=
  let st := strides b
  let s := (List.range 24).foldl (fun acc e => if st.all (fun x => x % 2 ^ e == 0) && st != [] then e else acc) 0
  Dsig.Verifier.StructSum.calls (F := Dsig.BinField.BinExt320) lr lρ
    (Dsig.Verifier.StructSum.blockTerm (Dsig.Verifier.WordRowsSpec.blockOf b) (fun _ => s) fun _ => Dsig.Piop.CommRingOps.one)

def counts (K : Key) : Counts :=
  let live := K.base.blocks.filter fun b => b.count != 0 && !b.templateAndRows.isEmpty
  { words := K.base.numWords
    flatRows := K.base.andRows.length
    flatTerms := rowsTerms K.base.andRows +
      ((K.base.mulRows.flatMap fun m => [m.lhs, m.rhs, m.lo, m.hi]).map projCost).sum
    mulRows := K.base.mulRows.length
    blocks := live.length
    blockInstances := (live.map (·.count)).sum
    blockTerms := (live.map fun b => rowsTerms b.templateAndRows).sum
    strided := (live.map fun b => (b.refs.filter affine).length).sum
    rangeSums := (live.map fun b => (strides b).length).sum
    rangeProducts := (live.map fun b => (strides b).length * (2 * clog2 b.count)).sum
    ssEqs := (live.map fun b => (blockCalls 20 (clog2 K.base.numWords) b).eqs).sum
    ssAutomata := (live.map fun b => (blockCalls 20 (clog2 K.base.numWords) b).automata).sum
    ssMuls := (live.map fun b => (blockCalls 20 (clog2 K.base.numWords) b).muls).sum
    callFamilies := (K.calls.map (·.families.length)).sum }

def fmt (name : String) (c : Counts) (ms : Float) : String :=
  s!"{name}: {ms} ms; words {c.words}, flat rows {c.flatRows}, flat terms {c.flatTerms}, mul rows {c.mulRows}, blocks {c.blocks} ({c.blockInstances} instances, template terms {c.blockTerms}), strided sums {c.strided} (x200 = {c.strided * 200} products), words rounded {Nat.nextPowerOfTwo c.words}, range sums if aligned {c.rangeSums} (2 log2 count each = {c.rangeProducts} products), StructSum blockTerm calls: {c.ssAutomata} automata, {c.ssEqs} eqs, {c.ssMuls} products, call families {c.callFamilies}"

def runOne (name : String) (f : Unit → Option Key) : IO (Option Key) := do
  let t0 ← IO.monoNanosNow
  let k := f ()
  match k with
  | none =>
    let t1 ← IO.monoNanosNow
    IO.println s!"{name}: no key ({(t1 - t0).toFloat / 1e6} ms)"
    return none
  | some K =>
    let t1 ← IO.monoNanosNow
    let c := counts (if t1 == 0 then default else K)
    IO.println (fmt name c ((t1 - t0).toFloat / 1e6))
    (← IO.getStdout).flush
    return some K

end PlanBench

open PlanBench in
def main (args : List String) : IO UInt32 := do
  match args with
  | [shape, n, t, mode, seed] =>
    let n := n.toNat!
    let t := t.toNat!
    let seed := seed.toNat!.toUInt64
    let t0 ← IO.monoNanosNow
    -- The plan depends on the clock reading so its computation is not moved before it.
    let seed := if t0 == 0 then seed + 1 else seed
    let (tms, insts) := if shape == "fib" then fibPlan n else censusPlan seed n t
    let lib : Nat → Option Tmpl := fun i => tms[i]?
    let ports := (insts.map (·.links.length)).sum
    let distinct := (insts.foldl (fun (s : Std.HashSet Nat) i => s.insert i.tmpl) {}).size
    let consts := (insts.flatMap fun i => i.links.filterMap fun l => match l with
      | .const c => some c | _ => none)
    let t1 ← IO.monoNanosNow
    IO.println s!"plan {shape}: {insts.length} instances, {distinct} distinct templates of {tms.size}, {ports} input ports, {consts.length} constant links ({(t1 - t0).toFloat / 1e6} ms to build)"
    (← IO.getStdout).flush
    let doSpec := mode == "spec" || mode == "both" || mode == "check"
    let doFast := mode == "fast" || mode == "both" || mode == "check"
    let ks ← if doSpec then runOne "planKey exact" fun _ => planKey lib insts else pure none
    let kf ← if doFast then runOne "planKeyC exact" fun _ => planKeyC .exact lib insts else pure none
    let kp ← if doFast then runOne "planKeyC pow2" fun _ => planKeyC .pow2 lib insts else pure none
    let kq ← if doFast then runOne "planKeyC pieces" fun _ => planKeyC .pieces lib insts else pure none
    if mode == "check" then
      IO.println s!"planKeyC exact == planKey exact: {kf == ks}"
      let ksp ← runOne "planKey pow2" fun _ => planKey lib insts .pow2
      IO.println s!"planKeyC pow2 == planKey pow2: {kp == ksp}"
      let ksq ← runOne "planKey pieces" fun _ => planKey lib insts .pieces
      IO.println s!"planKeyC pieces == planKey pieces: {kq == ksq}"
    return 0
  | _ =>
    IO.println "usage: slab-plan-bench <census|fib> <instances> <templates> <spec|fast|both|check> <seed>"
    return 1
