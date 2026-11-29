import Dsig.DarkCoord.DispatchBalance

/-! # `Dsig.DarkCoord.DispatchLocal` — the dark-dispatch per-provider relation

The relation `Local` of `crates/dsig-dark-coord/src/dark_dispatch.rs` as a Lean generator
`localCircuit`: one provider's 3-period, 2-bus unit commitment with 0..4 output levels. The
private plant (bus, minimum, capacity, ramp limits, initial level, first-segment width, period
availability, two marginal costs) is sealed to a public plant digest; the plan's levels are legal
steps; a backward Bellman table certifies a lower bound on the price-reduced cost; and the port
words (packed injections, the plan's cost, the lower bound) are sealed to a public port digest.

Public wires (`localPublicIds`, values supplied by the loader in this order):
* `0..3`: the `u32` limbs of `epoch[0]`, `epoch[1]`; `4`: the provider slot;
* `5..10`: the prices `p[t][bus]` at `5 + 2 t + bus`, as field elements (`i16`, so possibly
  `p61 - |p|`);
* `11..16`: the plant digest limbs; `17..22`: the port digest limbs.
-/

namespace Dsig.DarkCoord.Dispatch

open Dsig.Piop
open Dsig.DarkCoord
open Dsig.DarkCoord.R1csBuilder
open Dsig.Emit

set_option autoImplicit false

def plantTag : Nat := 0x554301
/-- `SHIFT = 4 · 32768`: the reduced cost `cost(q) + SHIFT - q · price` is non-negative. -/
def costShift : Nat := 4 * 32768

/-! ## 1. Generator pieces -/

/-- `k` unpacks of `n` bits each. -/
def unpacksR (n : Nat) : Nat → TB → List (List R1csLin × R1csLin) × TB
  | 0, b => ([], b)
  | k + 1, b =>
    let u := unpackBits n b
    let r := unpacksR n k u.2
    (u.1 :: r.1, r.2)

/-- `Σ_j 2^{s_j} x_j`. -/
def shiftSum : List (R1csLin × Nat) → R1csLin
  | [] => R1csLin.zero
  | (x, s) :: rest => linAdd (linScale (Fp61.ofNat (2 ^ s)) x) (shiftSum rest)

/-- `lt(x, y, 4) = 0`, i.e. `y ≤ x` on 4-bit values. -/
def notLtR (x y : R1csLin) (b : TB) : TB :=
  let o := ltBounded x y 4 b
  linEq o.1 R1csLin.zero o.2

/-- The plant's private fields, as recompositions of their bits. -/
structure PlantH where
  bus : R1csLin
  fields : List (List R1csLin × R1csLin)
  avail : List R1csLin
  m0 : List R1csLin × R1csLin
  m1 : List R1csLin × R1csLin

def PlantH.min (p : PlantH) : R1csLin := (p.fields.getD 0 ([], R1csLin.zero)).2
def PlantH.cap (p : PlantH) : R1csLin := (p.fields.getD 1 ([], R1csLin.zero)).2
def PlantH.up (p : PlantH) : R1csLin := (p.fields.getD 2 ([], R1csLin.zero)).2
def PlantH.down (p : PlantH) : R1csLin := (p.fields.getD 3 ([], R1csLin.zero)).2
def PlantH.initial (p : PlantH) : R1csLin := (p.fields.getD 4 ([], R1csLin.zero)).2
def PlantH.width (p : PlantH) : R1csLin := (p.fields.getD 5 ([], R1csLin.zero)).2
def PlantH.initBits (p : PlantH) : List R1csLin := (p.fields.getD 4 ([], R1csLin.zero)).1

/-- The low `u32` limb of the packed plant word `bus | fields << (1 + 3 i) | avail << (19 + t) |
    m0 << 22 | m1 << 30` and its high limb (bits 32..37, the top six bits of `m1`). -/
def PlantH.packedLo (p : PlantH) : R1csLin :=
  shiftSum [(p.bus, 0), (p.min, 1), (p.cap, 4), (p.up, 7), (p.down, 10), (p.initial, 13),
    (p.width, 16), (p.avail.getD 0 R1csLin.zero, 19), (p.avail.getD 1 R1csLin.zero, 20),
    (p.avail.getD 2 R1csLin.zero, 21), (p.m0.2, 22), (p.m1.1.getD 0 R1csLin.zero, 30),
    (p.m1.1.getD 1 R1csLin.zero, 31)]

def PlantH.packedHi (p : PlantH) : R1csLin :=
  shiftSum (p.m1.1.drop 2).zipIdx

/-- The plant opening, its seal, and its validity: `cap, up, down ≤ 4`, `min, initial, width ≤
    cap`, and not `0 < initial < min`. -/
def plantR (b : TB) : PlantH × TB :=
  let bus := unpackBits 1 b
  let fields := unpacksR 3 6 bus.2
  let avail := unpacksR 1 3 fields.2
  let m0 := unpackBits 8 avail.2
  let m1 := unpackBits 8 m0.2
  let salts := allocBases 8 m1.2
  let p : PlantH := ⟨bus.1.2, fields.1, avail.1.map (·.2), m0.1, m1.1⟩
  let sealed := sealWordsR (portHeaderR' plantTag)
    ([(p.packedLo, p.packedHi)] ++ saltPairs salts.1) ((List.range 6).map fun l => R1csLin.wire (11 + l))
    salts.2
  let four := R1csLin.constNat 4
  let v1 := notLtR four p.cap sealed
  let v2 := notLtR four p.up v1
  let v3 := notLtR four p.down v2
  let v4 := notLtR p.cap p.min v3
  let v5 := notLtR p.cap p.initial v4
  let v6 := notLtR p.cap p.width v5
  let initOn := ltBounded R1csLin.zero p.initial 4 v6
  let small := ltBounded p.initial p.min 4 initOn.2
  let inv := andBit initOn.1 small.1 small.2
  (p, linEq inv.1 R1csLin.zero inv.2)
where
  /-- Header limb pairs `(tag, epoch[0], epoch[1], slot)` with the slot a public wire. -/
  portHeaderR' (tag : Nat) : List (R1csLin × R1csLin) :=
    [(R1csLin.constNat tag, R1csLin.zero), (R1csLin.wire 0, R1csLin.wire 1),
     (R1csLin.wire 2, R1csLin.wire 3), (R1csLin.wire 4, R1csLin.zero)]

/-- Extend the cost table by the levels in `qs`: `costs[q + 1] = costs[q] + (q < width ? m0 : m1)`. -/
def costsAux (p : PlantH) : List Nat → List R1csLin → TB → List R1csLin × TB
  | [], cs, b => (cs, b)
  | q :: qs, cs, b =>
    let cheap := ltBounded (R1csLin.constNat q) p.width 4 b
    let nx := selectVal cheap.1 p.m0.2 p.m1.2 cheap.2
    costsAux p qs (cs ++ [linAdd (cs.getLast?.getD R1csLin.zero) nx.1]) nx.2

/-- The cost table `costs[q] = Σ_{j < q} (j < width ? m0 : m1)` for `q = 0..4`. -/
def costsR (p : PlantH) (b : TB) : List R1csLin × TB :=
  costsAux p (List.range 4) [R1csLin.zero] b

/-- `bits = k` on three bits: the product of `bits_j` or `1 - bits_j` by the bits of `k`. -/
def bitEq3R (bits : List R1csLin) (k : Nat) (b : TB) : R1csLin × TB :=
  let lit := fun j => if (k >>> j) % 2 = 1 then bits.getD j R1csLin.zero
    else notBit (bits.getD j R1csLin.zero)
  let p01 := andBit (lit 0) (lit 1) b
  andBit p01.1 (lit 2) p01.2

/-- Replace `acc` by `table[k]` when `bits = k`, for each `k` in `ks`. -/
def lookupAux (bits table : List R1csLin) : List Nat → R1csLin → TB → R1csLin × TB
  | [], acc, b => (acc, b)
  | k :: ks, acc, b =>
    let at_ := bitEq3R bits k b
    let s := selectVal at_.1 (table.getD k R1csLin.zero) acc at_.2
    lookupAux bits table ks s.1 s.2

/-- `table[bits]` for a 3-bit index into a 5-entry table (`table[0]` for indices above 4). -/
def lookupR (bits : List R1csLin) (table : List R1csLin) (b : TB) : R1csLin × TB :=
  lookupAux bits table [1, 2, 3, 4] (table.getD 0 R1csLin.zero) b

/-- The step-legality indicator of `Local::in_step_v`: `1` when level `cur` after `prev` is
    illegal in a period with the given availability bits. -/
def inStepR (p : PlantH) (notAv both prev cur : R1csLin) (b : TB) : R1csLin × TB :=
  let lo := ltBounded cur p.min 4 b
  let hi := ltBounded p.cap cur 4 lo.2
  let range := orBit lo.1 hi.1 hi.2
  let forbidden := orBit range.1 notAv range.2
  let on := ltBounded R1csLin.zero cur 4 forbidden.2
  let level := andBit on.1 forbidden.1 on.2
  let fastUp := ltBounded (linAdd prev p.up) cur 4 level.2
  let fastDown := ltBounded (linAdd cur p.down) prev 4 fastUp.2
  let fast := orBit fastUp.1 fastDown.1 fastDown.2
  let ramp := andBit both fast.1 fast.2
  orBit level.1 ramp.1 ramp.2

def priceWire (t bus : Nat) : R1csLin := R1csLin.wire (5 + 2 * t + bus)

/-- `SHIFT - next · price[t][b]` for the public price wire. -/
def shiftedPrice (t bus next : Nat) : R1csLin :=
  linSub (R1csLin.constNat costShift) (linScale (Fp61.ofNat next) (priceWire t bus))

/-- The inequalities `lt(rhs, dp[t][prior], 25) · legal(prior → next) = 0` for `prior ∈ priors`. -/
def bellPriorR (p : PlantH) (dp : List R1csLin) (t next : Nat) (notAv both rhs : R1csLin) :
    List Nat → TB → TB
  | [], b => b
  | prior :: priors, b =>
    let illegal := inStepR p notAv both (R1csLin.constNat prior) (R1csLin.constNat next) b
    let over := ltBounded rhs (dp.getD (5 * t + prior) R1csLin.zero) 25 illegal.2
    bellPriorR p dp t next notAv both rhs priors (eqZero over.1 (notBit illegal.1) over.2)

/-- The right-hand side `costs[next] + SHIFT - next · price + dp[t+1][next]` (no `dp` term in
    the last period), given the selected shifted price. -/
def bellRhs (costs dp : List R1csLin) (t next : Nat) (shifted : R1csLin) : R1csLin :=
  let stepCost := linAdd (costs.getD next R1csLin.zero) shifted
  if t + 1 < 3 then linAdd stepCost (dp.getD (5 * (t + 1) + next) R1csLin.zero) else stepCost

/-- The Bellman inequalities of period `t` for `next ∈ nexts` and every `prior`: for every `prior`
    from which `next` is a legal step, `dp[t][prior] ≤ rhs`. -/
def bellNextR (p : PlantH) (costs dp : List R1csLin) (t : Nat) (notAv both : R1csLin) :
    List Nat → TB → TB
  | [], b => b
  | next :: nexts, b =>
    let shifted := selectVal p.bus (shiftedPrice t 1 next) (shiftedPrice t 0 next) b
    bellNextR p costs dp t notAv both nexts
      (bellPriorR p dp t next notAv both (bellRhs costs dp t next shifted.1) (List.range 5) shifted.2)

def bellmanR (p : PlantH) (costs dp : List R1csLin) (t : Nat) (notAv both : R1csLin) (b : TB) : TB :=
  bellNextR p costs dp t notAv both (List.range 5) b

/-- Running state across periods: previous level, packed injections, cost. -/
structure PeriodAcc where
  prev : R1csLin
  inj : R1csLin
  cost : R1csLin

/-- Period `t`: the plan's level, its legality, its injection and charge, and the period's
    Bellman inequalities. -/
def periodR (p : PlantH) (costs dp : List R1csLin) (acc : PeriodAcc) (t : Nat) (b : TB) :
    PeriodAcc × TB :=
  let q := unpackBits 3 b
  let av := p.avail.getD t R1csLin.zero
  let notAv := notBit av
  let both := if t = 0 then (av, q.2) else andBit av (p.avail.getD (t - 1) R1csLin.zero) q.2
  let bad := inStepR p notAv both.1 acc.prev q.1.2 both.2
  let b1 := linEq bad.1 R1csLin.zero bad.2
  let inj := selectVal p.bus (linScale (Fp61.ofNat 8) q.1.2) q.1.2 b1
  let charge := lookupR q.1.1 costs inj.2
  let b2 := bellmanR p costs dp t notAv both.1 charge.2
  (⟨q.1.2, linAdd acc.inj (linScale (Fp61.ofNat (2 ^ (6 * t))) inj.1), linAdd acc.cost charge.1⟩, b2)

/-- The periods in `ts`, threading the running state. -/
def periodsR (p : PlantH) (costs dp : List R1csLin) : List Nat → PeriodAcc → TB → PeriodAcc × TB
  | [], acc, b => (acc, b)
  | t :: ts, acc, b =>
    let r := periodR p costs dp acc t b
    periodsR p costs dp ts r.1 r.2

def localNumPublic : Nat := 23

/-- The local relation. -/
def localB : TB :=
  let pub := allocBases localNumPublic TB.empty
  let plant := plantR pub.2
  let p := plant.1
  let salts := allocBases 8 plant.2
  let costs := costsR p salts.2
  let dp := unpacksR 23 15 costs.2
  let dpL := dp.1.map (·.2)
  let periods := periodsR p costs.1 dpL (List.range 3) ⟨p.initial, R1csLin.zero, R1csLin.zero⟩ dp.2
  let lower := lookupR p.initBits (dpL.take 5) periods.2
  sealWordsR (plantR.portHeaderR' portTag)
    ([(periods.1.inj, R1csLin.zero), (periods.1.cost, R1csLin.zero), (lower.1, R1csLin.zero)] ++
      saltPairs salts.1)
    ((List.range 6).map fun l => R1csLin.wire (17 + l)) lower.2

def localPublicIds : List Nat := List.range localNumPublic

def localCircuit : R1csCircuit :=
  { name := "dark-dispatch/local/v1".toByteArray.data.toList
    tape := finish localB 0 1
    publicIds := localPublicIds }

end Dsig.DarkCoord.Dispatch
