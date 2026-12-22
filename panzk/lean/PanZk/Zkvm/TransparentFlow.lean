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
row of a public table of the program. Hosts on one segment with one geometry
form a *group* (`groups`), and per group:

* ONE shift check, degree 3 over the group's `(port, lane)` rows (every host's
  ports padded to the group's port variables), ending at
  `eq(τ, (π, ρ)) Σ_k μ_k en_k (P_k + N_k)` (plus the chain terms);
* a public table's `N~(ρ)` computed from its rows;
* ONE lane batch over the lane variables of every `en`, `P` (through
  `eq(ρ, ·)`) and every record on the group's own segment (through `S_s~`, the
  carry automaton, or `eq(r, ·)`), whose reduced claim is the ONE word batch on
  the segment at `ρ₂`;
* for a host reading another segment, `N~(ρ)` reduced on it (a degree-2
  sum-check through `S_s~` and a word batch, or a word batch at the fixed row).

**What it exports.** Its table claims in the native order: per group one, then
one per host of the group reading another segment.

**What it takes as given.** Nothing. The public tables' rows are parameters
(`runs.txt`), compressed in the program with `τ_b` and `γ`. -/

namespace PanZk.Zkvm.TransparentFlow

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentLinks (Seg SegClaims verifyBatch prod dot eqTable eqFactors eqIndexFactors bitsPoint
  ceilLog2 Parse nat flag many seg)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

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
def shiftEval (xs ys : List V) (s : Nat) : VM F V := do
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
def pad (xs : List V) (n : Nat) : VM F (List V) := do
  return xs ++ (← (List.range (n - xs.length)).mapM fun _ => const 0)

/-- `eq_at_index(high, w)` for each word `w` of `used`: one product per word, or
the `eq` table of `high` when that is cheaper (`BilinearGather::eval`). -/
def wordEqs (high : List V) (used : List Nat) : VM F (List (Nat × V)) :=
  if used.length * high.length ≤ 2 ^ high.length then
    used.mapM fun w => do return (w, ← prod (← eqIndexFactors high w))
  else do
    let table ← eqTable high
    pure (used.map fun w => (w, table.getD w 0))

/-- `adjacent_link::BilinearGather` with the bit point `low` (`none` for the
zero point): `eq(low, x_<6) Σ_p row_p Σ_c col_c eq_at_index(x_≥6, words_{p,c})`.
`rows` pairs each row weight with its words, one per column weight. -/
def gather (low : Option (List V)) (rows : List (V × List Nat)) (cols : List V) (x : List V) : VM F V := do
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
def powers (beta : V) (n : Nat) : VM F (List V) := do
  let mut out := [← const 1]
  for _ in List.range (n - 1) do
    out := out ++ [← mul (out.getLast?.getD 0) beta]
  return out.take n

/-- `AdjacentLinkCo::groups`: the hosts of one segment with one
`(laneVars, strideVars)`, in the order of their first host; the group's port
variables are the largest of its hosts'. -/
structure Group where
  seg : Seg
  laneVars : Nat
  strideVars : Nat
  portVars : Nat
  /-- The hosts with their indices in `Adjacent.hosts`, in order. -/
  hosts : List (Nat × AHost)

def Group.rowVars (g : Group) : Nat := g.portVars + g.laneVars

def groups (A : Adjacent) : List Group :=
  A.hosts.zipIdx.foldl (init := []) fun gs (h, k) =>
    let same := fun (g : Group) => g.seg.vars == h.seg.vars && g.seg.sel == h.seg.sel
      && g.laneVars == h.laneVars && g.strideVars == h.strideVars
    if gs.any same then
      gs.map fun g => if same g then { g with portVars := max g.portVars h.portVars, hosts := g.hosts ++ [(k, h)] } else g
    else
      gs ++ [{ seg := h.seg, laneVars := h.laneVars, strideVars := h.strideVars, portVars := h.portVars, hosts := [(k, h)] }]

/-- `AdjacentHost::values`: `[en, P, N]`, and `E` for a chain host. -/
def AHost.values (h : AHost) : Nat := 3 + if h.chain then 1 else 0

/-- `Coins`: `τ_b`, `γ` (as many as the widest record), per group its row
point, per host its weight `μ_k` and, for a chain host, `μ_c`. -/
structure Coins where
  tauB : List V
  gamma : List V
  tau : List (List V)
  mu : List V
  muChain : List (Option V)

/-- `AdjacentLinkCo::bind` for a bound link: no description, then the draws:
per group its row point, then per host of the group `μ_k` (and `μ_c`). -/
def bind (A : Adjacent) : VM F Coins := do
  let tauB ← challenges 6
  let gamma ← challenges (A.hosts.foldl (fun m h => max m h.cols) 0)
  let mut tau := []
  let mut mu : List V := List.replicate A.hosts.length 0
  let mut muChain : List (Option V) := List.replicate A.hosts.length none
  for g in groups A do
    tau := tau ++ [← challenges g.rowVars]
    for (k, h) in g.hosts do
      mu := mu.set k (← challenge)
      if h.chain then
        muChain := muChain.set k (some (← challenge))
  return { tauB, gamma, tau, mu, muChain }

/-- `AdjacentLinkCo::shift_final_eval` on the sent values `v` (per host
`[en, P, N, (E)]`): `eq(τ, point) Σ_k μ_k en_k (P_k + N_k)
+ eq(τ_u, ρ) Σ_chain μ_c,k E_k (δ₀(π) + en_k)`. -/
def shiftFinal (g : Group) (c : Coins) (tau point v : List V) : VM F V := do
  let pv := g.portVars
  let delta0 ← prod (← eqIndexFactors (point.take pv) 0)
  let mut main := []
  let mut chain := []
  let mut off := 0
  for (k, h) in g.hosts do
    let en := v.getD off 0
    main := main ++ [← prod [en, ← add (v.getD (off + 1) 0) (v.getD (off + 2) 0), c.mu.getD k 0]]
    if let some mc := c.muChain.getD k none then
      chain := chain ++ [← prod [v.getD (off + 3) 0, ← add en delta0, mc]]
    off := off + h.values
  let out ← mul (← sum main) (← prod (← eqFactors tau point))
  if g.hosts.any (·.2.chain) then
    add out (← mul (← sum chain) (← prod (← eqFactors (tau.drop pv) (point.drop pv))))
  else return out

/-- The host's `(en, P)` gathers at the port point `π` (`en_gather`,
`port_gather`), and the record gather (`record_gather`). -/
def enWeight (h : AHost) (eqPi : List V) (x : List V) : VM F V := do
  gather none ((eqPi.zip h.ports).map fun (e, p) => (e, [p.1])) [← const 1] x

def portWeight (h : AHost) (c : Coins) (eqPi : List V) (x : List V) : VM F V :=
  gather (some c.tauB) ((eqPi.zip h.ports).map fun (e, p) => (e, p.2)) (c.gamma.take h.cols) x

def recordWeight (h : AHost) (c : Coins) (x : List V) : VM F V := do
  gather (some c.tauB) [(← const 1, h.record)] (c.gamma.take h.cols) x

/-- `adjacent_link::LaneW`: the lane weight a value of the lane batch is read
through: `eq(ρ, u)`, `S_s(ρ, u)`, or `eq(r, u)`. -/
inductive LaneW where
  | eq
  | shift (s : Nat)
  | row (r : Nat)

/-- `LaneW::eval`: `W~(ρ, ρ₂)`. -/
def LaneW.eval : LaneW → List V → List V → VM F V
  | .eq, rho, rho2 => do prod (← eqFactors rho rho2)
  | .shift s, rho, rho2 => shiftEval rho rho2 s
  | .row r, _, rho2 => do prod (← eqIndexFactors rho2 r)

/-- `AdjacentHost::local_n`: the lane weight of `N` when the record is the host
segment's own. -/
def AHost.localN (h : AHost) : Option LaneW :=
  match h.source with
  | .host => some (if h.shift then .shift h.offset else .row h.offset)
  | _ => none

/-- `AdjacentLinkCo::lane_claims`: each value the lane batch reduces, as its
index among the sent values, its lane weight and its gather. -/
def laneClaims (g : Group) (c : Coins) (eqPi : List V) : List (Nat × LaneW × (List V → VM F V)) := Id.run do
  let mut out := []
  let mut off := 0
  for (_, h) in g.hosts do
    out := out ++ [(off, .eq, enWeight h eqPi), (off + 1, .eq, portWeight h c eqPi)]
    if let some w := h.localN then
      out := out ++ [(off + 2, w, recordWeight h c)]
    if h.chain then
      out := out ++ [(off + 3, .shift 1, fun x => do gather none [(← const 1, [h.record.getD 0 0])] [← const 1] x)]
    off := off + h.values
  return out

/-- `AdjacentLinkCo::public_y`: `Y(v) = Σ_c γ_c Σ_b eq(τ_b, b) bit_b(row_v[c])`. -/
def publicY (h : AHost) (c : Coins) (rows : List (List Nat)) : VM F (List V) := do
  let eqB ← eqTable c.tauB
  rows.mapM fun row => do
    let words ← row.mapM fun w => lin 0 (((List.range 64).filter w.testBit).map fun b => (eqB.getD b 0, 1))
    dot (c.gamma.take h.cols) words

/-- `AdjacentLinkCo::public_n`: `Σ_v S_s(ρ, v) Y(v)` with both points padded to
`max(m, m_B)` bits, or `Y(r)`. -/
def publicN (h : AHost) (tblLaneVars : Nat) (rho y : List V) : VM F V := do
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

/-- `AdjacentLinkCo::verify_group`: the shift check over the group's rows, the
public tables' `N~(ρ)`, the lane batch ending in the one word batch on the
group's segment, then each other segment's source. -/
def verifyGroup (bitVars : Nat) (g : Group) (c : Coins) (tau : List V) : VM F (List (List V × V)) := do
  let pv := g.portVars
  let nv := g.hosts.foldl (fun n (_, h) => n + h.values) 0
  let (point, reduced) ← verifyRounds (← const 0) g.rowVars 3
  let pi := point.take pv
  let rho := point.drop pv
  let sv ← recv nv
  assertZero (← add reduced (← shiftFinal g c tau point sv))
  let mut off := 0
  for (_, h) in g.hosts do
    if let .table lv rows := h.source then
      assertZero (← add (sv.getD (off + 2) 0) (← publicN h lv rho (← publicY h c rows)))
    off := off + h.values
  let claims := laneClaims g c (← eqTable pi)
  let pows ← powers (← challenge) claims.length
  let claimed ← dot pows (claims.map fun (i, _, _) => sv.getD i 0)
  let (rho2, reduced) ← verifyRounds claimed g.laneVars 2
  let coefs ← (claims.zip pows).mapM fun ((_, w, _), b) => do mul b (← w.eval rho rho2)
  let wordClaims : SegClaims F :=
    { seg := g.seg, lo := g.strideVars, shared := rho2, values := [reduced],
      weights := fun x => do
        let terms ← (claims.zip coefs).mapM fun ((_, _, l), k) => do mul k (← l x)
        return [← sum terms] }
  let mut out := [← verifyBatch bitVars wordClaims]
  off := 0
  for (_, h) in g.hosts do
    let nRho := sv.getD (off + 2) 0
    off := off + h.values
    let .segment srcSeg srcLaneVars srcStride := h.source | continue
    let (pt, value, scaled) ←
      if h.shift then do
        let (rho2s, reduced) ← verifyRounds nRho srcLaneVars 2
        let n := max g.laneVars srcLaneVars
        let scale ← shiftEval (← pad rho n) (← pad rho2s n) h.offset
        pure (rho2s, reduced, some scale)
      else pure (← bitsPoint h.offset srcLaneVars, nRho, none)
    let sourceClaims : SegClaims F :=
      { seg := srcSeg, lo := srcStride, shared := pt, values := [value],
        weights := fun x => do
          let l ← recordWeight h c x
          match scaled with
          | some k => return [← mul k l]
          | none => return [l] }
    out := out ++ [← verifyBatch bitVars sourceClaims]
  return out

/-- `AdjacentLinkCo::verify_in` in the transparent mode for the shape `A`,
after the run's counter word. It ends by exporting the table claims. -/
def verify (A : Adjacent) : VM F Unit := do
  let c ← bind A
  let mut claims := []
  for (g, gi) in (groups A).zipIdx do
    claims := claims ++ (← verifyGroup A.bitVars g c (c.tau.getD gi []))
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- The `adjacent_link` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM F Unit) := (parse ps).map verify

end PanZk.Zkvm.TransparentFlow
