import PanZk.Zkvm.TransparentLinks

/-! # The static links' transparent verifier

`dsig_slab::adjacent_link::AdjacentLinkCo::verify_in` in the transparent mode,
as a `TransparentVm.VM` program. SemVM's transparent verifier
(`SemVmProgram::verify_transparent`) runs it as the run `adjacent_link`, built
by `SemVmProgram::adjacent_co` (always `bound`).

**What it checks.** For every host (a region segment with ports), every enabled
port holds the record of its target row: the next lane of the same segment (a
*local shift*, optionally with the *chain* condition that the active lanes are
one chain from lane 0), lane `u + s` or one fixed row of another segment, or a
row of a public table of the program:

* the shift check, degree 3 over the host's `(port, lane)` rows, ending at
  `eq(τ, (π, ρ)) en (P + N)` (plus the chain term);
* for a local shift, the lane batch against `eq(ρ, ρ₂) X + S_s~(ρ, ρ₂) Y`
  (`shift_eval`, the carry automaton) and one word batch on the host;
* for a static host, the word batch of `en` and `P` on the host, and `N~(ρ)`
  reduced on the source (a degree-2 sum-check through `S_s~` and a word batch,
  or a word batch at the fixed row), or computed directly from the public
  table's rows.

**What it exports.** Its table claims in the native order: per local host one,
per static host on a segment two (host, source), per public-table host one.

**What it takes as given.** Nothing. The public tables' rows are parameters
(`runs.txt`), compressed in the program with `τ_b` and `γ`. -/

namespace PanZk.Zkvm.TransparentFlow

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Seg SegClaims verifyBatch prod dot eqTable eqFactors eqIndexFactors bitsPoint
  ceilLog2 Parse nat flag many seg)
open Dsig.BinField

set_option autoImplicit false

/-! ## The shape -/

/-- `adjacent_link::RecordSource`. -/
inductive Source where
  /-- The host's own segment. -/
  | host
  /-- Another segment (`StaticSource`). -/
  | segment (seg : Seg) (laneVars strideVars : Nat)
  /-- A public table (`PublicTable`): its lane variables and rows. -/
  | table (laneVars : Nat) (rows : List (List Nat))

/-- `adjacent_link::AdjacentHost`. `shift` selects `StaticTarget::Shift(offset)`
over `StaticTarget::Row(offset)`; a port is its `en` word and value words. -/
structure AHost where
  seg : Seg
  laneVars : Nat
  strideVars : Nat
  shift : Bool
  offset : Nat
  chain : Bool
  source : Source
  record : List Nat
  ports : List (Nat × List Nat)

def AHost.cols (h : AHost) : Nat := h.record.length

/-- `AdjacentHost::port_vars`. -/
def AHost.portVars (h : AHost) : Nat := ceilLog2 (max h.ports.length 1)

/-- `AdjacentHost::row_vars`: port variables low, lane variables high. -/
def AHost.rowVars (h : AHost) : Nat := h.portVars + h.laneVars

/-- `AdjacentHost::local_shift`. -/
def AHost.local (h : AHost) : Bool := h.shift && h.source matches .host

/-- `AdjacentLinkCo` (bound) with `Layout::bit_vars`. -/
structure Adjacent where
  bitVars : Nat
  hosts : List AHost

/-- What `AdjacentLinkCo::check` requires of a shape (and that segments fit the table). -/
def Adjacent.ok (A : Adjacent) : Bool :=
  let segOk := fun (s : Seg) => s.vars ≤ A.bitVars && s.sel < 2 ^ (A.bitVars - s.vars)
  !A.hosts.isEmpty && A.hosts.all fun h =>
    let words := 2 ^ (h.strideVars - 6)
    let srcOk := match h.source with
      | .host => true
      | .segment s lv sv => segOk s && 6 ≤ sv && s.vars == lv + sv && h.record.all (· < 2 ^ (sv - 6))
      | .table lv rows => rows.length ≤ 2 ^ lv && h.record == List.range h.cols && rows.all (·.length == h.cols)
    let srcLaneVars := match h.source with
      | .host => h.laneVars
      | .segment _ lv _ => lv
      | .table lv _ => lv
    segOk h.seg && 6 ≤ h.strideVars && h.seg.vars == h.laneVars + h.strideVars && srcOk
      && (if h.shift then 1 ≤ h.offset || h.source matches .table .. else h.offset < 2 ^ srcLaneVars)
      && !h.record.isEmpty && !h.ports.isEmpty && (!h.chain || (h.local && h.offset == 1 && h.ports.length ≤ 2))
      && h.ports.all fun (en, vals) =>
        vals.length == h.cols && vals.head? == some en && en < words && vals.all (· < words)

/-! ## Reading a shape from `runs.txt` -/

/-- The parameters of an `adjacent_link` run, in the order
`AdjacentLinkCo::transparent_shape` writes them:

```text
bit_vars hosts
  per host: seg_vars seg_sel lane_vars stride_vars target(0 shift, 1 row) offset chain
            source(0 host, 1 segment, 2 public)
            [segment: seg_vars seg_sel lane_vars stride_vars] [public: lane_vars rows]
            cols record_word.. ports (en_word val_word..)..
            [public: the rows' words, row-major]
```
-/
def adjacent : Parse Adjacent := do
  let bitVars ← nat
  let hosts ← many (← nat) do
    let s ← seg
    let laneVars ← nat
    let strideVars ← nat
    let shift := (← nat) == 0
    let offset ← nat
    let chain ← flag
    let kind ← nat
    let src ← match kind with
      | 0 => pure (Sum.inl Source.host)
      | 1 => do
        let ss ← seg
        let lv ← nat
        let sv ← nat
        pure (Sum.inl (Source.segment ss lv sv))
      | 2 => do
        let lv ← nat
        let n ← nat
        pure (Sum.inr (lv, n))
      | _ => failure
    let cols ← nat
    let record ← many cols nat
    let ports ← many (← nat) do
      let en ← nat
      let vals ← many cols nat
      pure (en, vals)
    let source ← match src with
      | .inl s => pure s
      | .inr (lv, n) => do pure (Source.table lv (← many n (many cols nat)))
    pure { seg := s, laneVars, strideVars, shift, offset, chain, source, record, ports : AHost }
  pure { bitVars, hosts }

def parse (ps : List Nat) : Option Adjacent :=
  match adjacent.run ps with
  | some (A, []) => if A.ok then some A else none
  | _ => none

/-! ## Public scalars -/

/-- `adjacent_link::shift_eval`: the extension of `[y = x + s]` on `n`-bit
integers (low bit first, no wrap), a two-state carry automaton. -/
def shiftEval (xs ys : List V) (s : Nat) : VM V := do
  let n := xs.length
  if s >>> n != 0 then return ← const 0
  let mut c0 ← const 1
  let mut c1 ← const 0
  for ((x, y), i) in (xs.zip ys).zipIdx do
    let same ← lin 1 [(x, 1), (y, 1)]
    let upStay ← mul (← lin 1 [(x, 1)]) y
    let upCarry ← mul x (← lin 1 [(y, 1)])
    if s.testBit i then
      let n0 ← mul c0 upStay
      let n1 ← add (← mul c0 upCarry) (← mul c1 same)
      c0 := n0
      c1 := n1
    else
      let n0 ← add (← mul c0 same) (← mul c1 upStay)
      let n1 ← mul c1 upCarry
      c0 := n0
      c1 := n1
  return c0

/-- `x` padded with zeros to `n` coordinates (`adjacent_link::pad`). -/
def pad (xs : List V) (n : Nat) : VM (List V) := do
  return xs ++ (← (List.range (n - xs.length)).mapM fun _ => const 0)

/-- `eq_at_index(high, w)` for each word `w` of `used`: one product per word, or
the `eq` table of `high` when that is cheaper (`BilinearGather::eval`). -/
def wordEqs (high : List V) (used : List Nat) : VM (List (Nat × V)) :=
  if used.length * high.length ≤ 2 ^ high.length then
    used.mapM fun w => do return (w, ← prod (← eqIndexFactors high w))
  else do
    let table ← eqTable high
    pure (used.map fun w => (w, table.getD w 0))

/-- `adjacent_link::BilinearGather` with the bit point `low` (`none` for the
zero point): `eq(low, x_<6) Σ_p row_p Σ_c col_c eq_at_index(x_≥6, words_{p,c})`.
`rows` pairs each row weight with its words, one per column weight. -/
def gather (low : Option (List V)) (rows : List (V × List Nat)) (cols : List V) (x : List V) : VM V := do
  let used := (rows.flatMap (·.2)).eraseDups
  let eqs ← wordEqs (x.drop 6) used
  let lowF ← match low with
    | some l => eqFactors l (x.take 6)
    | none => eqIndexFactors (x.take 6) 0
  let mut terms := []
  for (rw, ws) in rows do
    let inner ← dot cols (ws.map fun w => (eqs.lookup w).getD 0)
    terms := terms ++ [← mul rw inner]
  prod ((← sum terms) :: lowF)

/-- `[1, β, β², ..]`, `n` of them. -/
def powers (beta : V) (n : Nat) : VM (List V) := do
  let mut out := [← const 1]
  for _ in List.range (n - 1) do
    out := out ++ [← mul (out.getLast?.getD 0) beta]
  return out.take n

/-- `Coins`: `τ_b`, `γ` (as many as the widest record), per host its row point
and, for a chain host, `μ_c`. -/
structure Coins where
  tauB : List V
  gamma : List V
  tau : List (List V)
  muChain : List (Option V)

/-- `AdjacentLinkCo::bind` for a bound link: no description, then the draws. -/
def bind (A : Adjacent) : VM Coins := do
  let tauB ← challenges 6
  let gamma ← challenges (A.hosts.foldl (fun m h => max m h.cols) 0)
  let mut tau := []
  let mut muChain := []
  for h in A.hosts do
    tau := tau ++ [← challenges h.rowVars]
    muChain := muChain ++ [← if h.chain then some <$> challenge else pure none]
  return { tauB, gamma, tau, muChain }

/-- `AdjacentLinkCo::shift_final_eval`: `eq(τ, point) en (P + N)`, plus
`μ_c eq(τ_u, ρ) E (δ₀(π) + en)` for a chain host. -/
def shiftFinal (h : AHost) (tau : List V) (mu : Option V) (point v : List V) : VM V := do
  let eqTau ← prod (← eqFactors tau point)
  let shiftTerm ← prod [v.getD 0 0, ← add (v.getD 1 0) (v.getD 2 0), eqTau]
  let some mu := mu | return shiftTerm
  let pv := h.portVars
  let eqTauU ← prod (← eqFactors (tau.drop pv) (point.drop pv))
  let delta0 ← prod (← eqIndexFactors (point.take pv) 0)
  add shiftTerm (← prod [v.getD 3 0, ← add (v.getD 0 0) delta0, mu, eqTauU])

/-- The host's `(en, P)` gathers at the port point `π` (`en_gather`,
`port_gather`), and the record gather (`record_gather`). -/
def enWeight (h : AHost) (eqPi : List V) (x : List V) : VM V := do
  gather none ((eqPi.zip h.ports).map fun (e, p) => (e, [p.1])) [← const 1] x

def portWeight (h : AHost) (c : Coins) (eqPi : List V) (x : List V) : VM V :=
  gather (some c.tauB) ((eqPi.zip h.ports).map fun (e, p) => (e, p.2)) (c.gamma.take h.cols) x

def recordWeight (h : AHost) (c : Coins) (x : List V) : VM V := do
  gather (some c.tauB) [(← const 1, h.record)] (c.gamma.take h.cols) x

/-- `AdjacentLinkCo::word_claims`: the local host's word batch at `ρ₂`. -/
def wordClaims (h : AHost) (c : Coins) (pi rho2 vals : List V) : VM SegClaims := do
  let eqPi ← eqTable pi
  return { seg := h.seg, lo := h.strideVars, shared := rho2, values := vals.take (3 + if h.chain then 1 else 0),
           weights := fun x => do
             let ws := [← enWeight h eqPi x, ← portWeight h c eqPi x, ← recordWeight h c x]
             if h.chain then
               return ws ++ [← gather none [(← const 1, [h.record.getD 0 0])] [← const 1] x]
             else return ws }

/-- `AdjacentLinkCo::host_claims`: a static host's `en` and `P` at `ρ`. -/
def hostClaims (h : AHost) (c : Coins) (pi rho vals : List V) : VM SegClaims := do
  let eqPi ← eqTable pi
  return { seg := h.seg, lo := h.strideVars, shared := rho, values := vals.take 2,
           weights := fun x => do return [← enWeight h eqPi x, ← portWeight h c eqPi x] }

/-- `AdjacentLinkCo::public_y`: `Y(v) = Σ_c γ_c Σ_b eq(τ_b, b) bit_b(row_v[c])`. -/
def publicY (h : AHost) (c : Coins) (rows : List (List Nat)) : VM (List V) := do
  let eqB ← eqTable c.tauB
  rows.mapM fun row => do
    let words ← row.mapM fun w => lin 0 (((List.range 64).filter w.testBit).map fun b => (eqB.getD b 0, 1))
    dot (c.gamma.take h.cols) words

/-- `AdjacentLinkCo::public_n`: `Σ_v S_s(ρ, v) Y(v)` with both points padded to
`max(m, m_B)` bits, or `Y(r)`. -/
def publicN (h : AHost) (tblLaneVars : Nat) (rho y : List V) : VM V := do
  if h.shift then
    let x ← pad rho (max h.laneVars tblLaneVars)
    let s := h.offset
    let terms ← (y.zipIdx.filter fun (_, v) => s ≤ v).mapM fun (yv, v) => do
      mul yv (← prod (← eqIndexFactors x (v - s)))
    sum terms
  else
    match y[h.offset]? with
    | some yr => pure yr
    | none => const 0

/-- `AdjacentLinkCo::verify_static`. -/
def verifyStatic (bitVars : Nat) (h : AHost) (c : Coins) (tau : List V) : VM (List (List V × V)) := do
  let pv := h.portVars
  let (point, reduced) ← verifyRounds (← const 0) h.rowVars 3
  let pi := point.take pv
  let rho := point.drop pv
  let sv ← recv 3
  assertZero (← add reduced (← shiftFinal h tau none point sv))
  let claim ← verifyBatch bitVars (← hostClaims h c pi rho sv)
  let nRho := sv.getD 2 0
  match h.source with
  | .table lv rows =>
    assertZero (← add nRho (← publicN h lv rho (← publicY h c rows)))
    return [claim]
  | _ => pure ()
  let (srcSeg, srcLaneVars, srcStride) := match h.source with
    | .segment s lv sv => (s, lv, sv)
    | _ => (h.seg, h.laneVars, h.strideVars)
  let (srcPt, aVal) ←
    if h.shift then do
      let (rho2, reduced) ← verifyRounds nRho srcLaneVars 2
      let lv ← recv1
      let n := max h.laneVars srcLaneVars
      let se ← shiftEval (← pad rho n) (← pad rho2 n) h.offset
      assertZero (← add reduced (← mul lv se))
      pure (rho2, lv)
    else pure (← bitsPoint h.offset srcLaneVars, nRho)
  let recordClaims : SegClaims :=
    { seg := srcSeg, lo := srcStride, shared := srcPt, values := [aVal],
      weights := fun x => do return [← recordWeight h c x] }
  return [claim, ← verifyBatch bitVars recordClaims]

/-- `AdjacentLinkCo::verify_in` in the transparent mode for the shape `A`,
after the run's counter word. It ends by exporting the table claims. -/
def verify (A : Adjacent) : VM Unit := do
  let c ← bind A
  let mut claims := []
  for (h, k) in A.hosts.zipIdx do
    let tau := c.tau.getD k []
    if !h.local then
      claims := claims ++ (← verifyStatic A.bitVars h c tau)
      continue
    let pv := h.portVars
    let nv := 3 + if h.chain then 1 else 0
    let (point, reduced) ← verifyRounds (← const 0) h.rowVars 3
    let pi := point.take pv
    let rho := point.drop pv
    let sv ← recv nv
    assertZero (← add reduced (← shiftFinal h tau (c.muChain.getD k none) point sv))
    let g ← powers (← challenge) nv
    let (rho2, reduced) ← verifyRounds (← dot g sv) h.laneVars 2
    let lv ← recv nv
    -- `lane_xy`: `X = g₀ en + g₁ P`, `Y = g₂ A (+ g₃ a)`.
    let x ← dot (g.take 2) (lv.take 2)
    let y ← dot (g.drop 2) (lv.drop 2)
    let eqR ← prod (← eqFactors rho rho2)
    let se ← shiftEval rho rho2 h.offset
    assertZero (← lin 0 [(reduced, 1), (← mul x eqR, 1), (← mul y se, 1)])
    claims := claims ++ [← verifyBatch A.bitVars (← wordClaims h c pi rho2 lv)]
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- The `adjacent_link` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM Unit) := (parse ps).map verify

end PanZk.Zkvm.TransparentFlow
