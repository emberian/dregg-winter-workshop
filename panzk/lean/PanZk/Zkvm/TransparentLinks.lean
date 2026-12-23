import PanZk.Zkvm.TransparentVm
import PanZk.Zkvm.SemVmLabels

/-! # The pointer link's transparent verifier

`dsig_slab::pointer_link::PointerLinkCo::verify_in` in the transparent mode,
as a `TransparentVm.VM` program. SemVM's transparent verifier
(`SemVmProgram::verify_transparent`) runs it as the runs `arena_link`,
`hash_link` and each `exec_link` (one per record width); all are this one
family at different shapes (`Link`).

**What it checks.** Every enabled port of every host lane holds the columns
(and, for an indexed target, the address) of the target entry its committed
one-hot pointer selects:

* the index sum-check `Σ_j access(j) M(j) = rv` over the `w` entry variables,
  ending at `access~(r) · M~(r)` with `M~(r)` computed from the parts' sent
  values (a part's columns combined by the powers of `γ`), the part selectors
  and the address polynomial;
* without shared rounds: the hosts' shares add up to `access~(r)` and `rv`;
  per host, the row sum-check of degree `max(d + 2, 3)` against
  `access_k + λ₂ rv_k + λ live_k Σ_i α_i π(r_i)`, ending at the row summand of
  the sent row values times `eq(τ_k, (π, ρ))`; and one claim batch per target
  part, host segment and pointer segment;
* with shared rounds (`Link.shared`, as SemVM runs every link): one row
  sum-check for all hosts against `access~(r) + λ₂ rv + λ Σ_k live_k Σ_i α_ki π(r_i)`,
  over as many variables as the host with most rows has, ending at the sum of
  the hosts' row summands, each times `eq(τ_k, point_<n_k) Π_{j ≥ n_k} (1 + point_j)`
  (a host's row point is the first `n_k` coordinates of the one point, and no
  share is sent); and one ragged sum-check for the claims of every segment:
  the parts, the host segments and the pointer segments.

**What it exports.** Its table claims and nothing else, in the order the
native verifier returns them: one per target part, then per host the host
segment's claim and the pointer segment's claim. A claim is the table point
(`Layout::lift` of the segment point: the batch's point with the shared block
spliced in, then the constant bits that place the segment) followed by the
value the prover sent for the segment's extension there. Whoever opens the
child's table is responsible for those values.

**What it takes as given.** Nothing. Every scalar the verifier uses (`eq`
polynomials, part selectors, the live-port weight, the mirror products, powers
of the batching challenges, gather weights) is computed here from the drawn
values. The shape (`Link`) is the receiver's: it is fixed by the child's
program and trace shape, and `runs.txt` carries it as the natural numbers
`parse` reads (written by `transparent_child::pointer_link_parameters`).

The family is the bound form (`PointerLinkCo::bound`, which `build_link`
always applies): `bind` absorbs no description of the target and hosts,
because the child's statement already names them. -/

namespace PanZk.Zkvm.TransparentLinks

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## The shape -/

/-- A committed segment as `Layout::lift` sees it: its variables and the index
`offset >> vars` of its aligned block of the table. -/
structure Seg where
  vars : Nat
  sel : Nat
  deriving Repr, Inhabited

/-- `pointer_link::TargetPart`: `2^entryVars` records of `2^slotVars` bits;
`columns` holds the bit offset of each column's word for entry 0. -/
structure Part where
  seg : Seg
  entryVars : Nat
  slotVars : Nat
  columns : List Nat
  deriving Repr, Inhabited

/-- The word of the segment above its entry block that the column at bit `base` is in: its word in the slot, then the bits above the
entries. -/
def Part.word (p : Part) (base : Nat) : Nat :=
  base % 2 ^ p.slotVars / 64 + base / 2 ^ (p.slotVars + p.entryVars) * 2 ^ (p.slotVars - 6)

/-- `pointer_link::LinkPort`: word indices of a host lane. -/
structure Port where
  enWord : Nat
  valWords : List Nat
  addrWord : Option Nat
  deriving Repr, Inhabited

/-- `LinkPort::coord_words`: the columns, then the address. -/
def Port.coordWords (p : Port) : List Nat := p.valWords ++ p.addrWord.toList

/-- `pointer_link::LinkHost`: `2^laneVars` lanes of `2^strideVars` bits, the
pointer segment beside it, its ports. -/
structure Host where
  seg : Seg
  laneVars : Nat
  strideVars : Nat
  ptrSeg : Seg
  ports : List Port
  deriving Repr, Inhabited

/-- The smallest `k` with `n ≤ 2^k` (`next_power_of_two().trailing_zeros()`). -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `LinkHost::port_vars`. -/
def Host.portVars (h : Host) : Nat := ceilLog2 (max h.ports.length 1)

/-- `LinkHost::row_vars`: the port variables, then the lane variables. -/
def Host.rowVars (h : Host) : Nat := h.portVars + h.laneVars

/-- `pointer_link::PointerLinkCo` with the layout facts its verifier reads:
`bitVars` is `Layout::bit_vars`, `widths` the pointer's chunk widths, `shared`
is `shared_batches`. -/
structure Link where
  bitVars : Nat
  shared : Bool
  indexed : Bool
  parts : List Part
  widths : List Nat
  hosts : List Host
  deriving Repr, Inhabited

/-- `LinkTarget::columns`. -/
def Link.ncols (L : Link) : Nat := (L.parts.head?.map (·.columns.length)).getD 0

/-- `LinkTarget::coords`: the columns, and the address of an indexed target. -/
def Link.coords (L : Link) : Nat := L.ncols + (if L.indexed then 1 else 0)

/-- `LinkTarget::placement`: the entry variables `w` (at least 1) and the first
entry of each part, the parts placed largest first with ties in order. -/
def Link.placement (L : Link) : Nat × List Nat :=
  let ev := fun k => (L.parts.getD k default).entryVars
  let order := (List.range L.parts.length).mergeSort fun a b => ev b ≤ ev a
  let (next, firsts) := order.foldl (fun (acc : Nat × List (Nat × Nat)) k => (acc.1 + 2 ^ ev k, (k, acc.1) :: acc.2)) (0, [])
  (max (ceilLog2 next) 1, (List.range L.parts.length).map fun k => (firsts.lookup k).getD 0)

/-- `LinkTarget::entry_vars`. -/
def Link.entryVars (L : Link) : Nat := L.placement.1

/-- `PointerLinkCo::chunk_offset`: bit offset of chunk `i` in the pointer word. -/
def Link.chunkOffset (L : Link) (i : Nat) : Nat := ((L.widths.take i).map (2 ^ ·)).sum

/-- `PointerLinkCo::chunk_shift`: first bit of `sigma` that chunk `i` covers. -/
def Link.chunkShift (L : Link) (i : Nat) : Nat := (L.widths.take i).sum

/-- `PointerLinkCo::row_degree`. -/
def Link.rowDegree (L : Link) : Nat := max (L.widths.length + 2) 3

/-- What `PointerLinkCo::check` and `LinkTarget::fits` require of a shape, and
what `PointerLinkCo::new` makes of the widths. The widths do not increase, which aligns each chunk in the
pointer word (`TransparentLinksSound.shapeOf_valid`). -/
def Link.ok (L : Link) : Bool :=
  let w := L.entryVars
  let seg := fun (s : Seg) => s.vars ≤ L.bitVars && s.sel < 2 ^ (L.bitVars - s.vars)
  !L.parts.isEmpty && !L.hosts.isEmpty && !L.widths.isEmpty && w ≤ 32
    && L.widths.sum == w && L.widths.all (· ≤ 6) && decide (L.widths.Pairwise fun a b => b ≤ a) && (L.widths.map (2 ^ ·)).sum ≤ 64
    && L.parts.all (fun p =>
      seg p.seg && 6 ≤ p.slotVars && p.slotVars + p.entryVars ≤ p.seg.vars && !p.columns.isEmpty
        && p.columns.length == L.ncols
        && p.columns.all fun base =>
          base % 64 == 0 && base < 2 ^ p.seg.vars && base % 2 ^ p.slotVars + 64 ≤ 2 ^ p.slotVars
            && (base / 2 ^ p.slotVars) % 2 ^ p.entryVars == 0)
    && L.hosts.all (fun h =>
      seg h.seg && seg h.ptrSeg && 6 ≤ h.strideVars && h.seg.vars == h.laneVars + h.strideVars
        && h.ptrSeg.vars == h.laneVars + 6 + h.portVars && !h.ports.isEmpty
        && h.ports.all fun p =>
          p.valWords.length == L.ncols && p.addrWord.isSome == L.indexed
            && (p.enWord :: p.coordWords).all (· < 2 ^ (h.strideVars - 6)))

/-! ## Reading a shape from `runs.txt` -/

abbrev Parse := StateT (List Nat) Option

def nat : Parse Nat := do
  let x :: xs ← get | failure
  set xs
  pure x

def flag : Parse Bool := do
  match ← nat with
  | 0 => pure false
  | 1 => pure true
  | _ => failure

def many {α : Type} (n : Nat) (p : Parse α) : Parse (List α) := (List.range n).mapM fun _ => p

def seg : Parse Seg := do
  let vars ← nat
  let sel ← nat
  pure { vars, sel }

/-- The parameters of a `pointer_link` run, in the order
`transparent_child::pointer_link_parameters` writes them:

```text
bit_vars shared indexed parts columns
  per part:  seg_vars seg_sel entry_vars slot_vars column..
chunks width..
hosts
  per host:  seg_vars seg_sel lane_vars stride_vars ptr_seg_vars ptr_seg_sel ports
    per port:  en_word val_word.. [addr_word when indexed]
```
-/
def link : Parse Link := do
  let bitVars ← nat
  let shared ← flag
  let indexed ← flag
  let nparts ← nat
  let ncols ← nat
  let parts ← many nparts do
    let s ← seg
    let entryVars ← nat
    let slotVars ← nat
    let columns ← many ncols nat
    pure { seg := s, entryVars, slotVars, columns : Part }
  let widths ← many (← nat) nat
  let hosts ← many (← nat) do
    let s ← seg
    let laneVars ← nat
    let strideVars ← nat
    let ptrSeg ← seg
    let ports ← many (← nat) do
      let enWord ← nat
      let valWords ← many ncols nat
      let addrWord ← if indexed then some <$> nat else pure none
      pure { enWord, valWords, addrWord : Port }
    pure { seg := s, laneVars, strideVars, ptrSeg, ports : Host }
  pure { bitVars, shared, indexed, parts, widths, hosts }

/-- The shape a parameter list spells, when it spells one that
`PointerLinkCo::new` accepts and nothing follows it. -/
def parse (ps : List Nat) : Option Link :=
  match link.run ps with
  | some (L, []) => if L.ok then some L else none
  | _ => none

/-! ## Public scalars -/

/-- The product of `xs` (one for none). -/
def prod : List V → VM F V
  | [] => const 1
  | x :: xs => xs.foldlM mul x

/-- `Σ_i x_i y_i`. -/
def dot (xs ys : List V) : VM F V :=
  marked .dot [] (((xs.zip ys).map (·.1)) ++ (xs.zip ys).map (·.2)) (fun v => [v]) do sum (← (xs.zip ys).mapM fun (x, y) => mul x y)

/-- `Σ_i β^i x_i`, by Horner's rule from the last value. -/
def horner (xs : List V) (beta : V) : VM F V :=
  marked .horner [] (xs ++ [beta]) (fun v => [v]) do
    match xs.reverse with
    | [] => const 0
    | v :: vs => vs.foldlM (fun acc v => do add (← mul acc beta) v) v

/-- The factors `1 + x_i + y_i` of `dsig_field::poly::eq_eval` in characteristic two. -/
def eqFactors (xs ys : List V) : VM F (List V) := (xs.zip ys).mapM fun (x, y) => lin 1 [(x, 1), (y, 1)]

/-- The factors of `dsig_field::poly::eq_at_index`: `r_i` where bit `i` of
`idx` is set, `1 + r_i` where it is not. -/
def eqIndexFactors (pt : List V) (idx : Nat) : VM F (List V) :=
  pt.zipIdx.mapM fun (r, i) => if idx.testBit i then pure r else lin 1 [(r, 1)]

/-- `dsig_field::poly::eq_table`: `eq(pt, x)` for every `x`, variable 0 the low bit. -/
def eqTableSteps : List V → VM F (List V)
  | [] => do return [← const 1]
  | r0 :: rest => do
    let mut table := [← lin 1 [(r0, 1)], r0]
    for r in rest do
      let hi ← table.mapM fun t => mul t r
      let lo ← (table.zip hi).mapM fun (t, h) => add t h
      table := lo ++ hi
    return table

/-- `eqTableSteps`, one structured operation. -/
def eqTable (pt : List V) : VM F (List V) := marked .table [] pt id (eqTableSteps pt)

/-- Each word `w` of `used` with `eq(hi, w)`, one structured operation. -/
def wordProducts (hi : List V) (used : List Nat) : VM F (List (Nat × V)) :=
  marked .index used hi (·.map (·.2)) (used.mapM fun w => do return (w, ← prod (← eqIndexFactors hi w)))

/-- `Π low · eq(hi, w)` for each word `w` of `words`, one structured operation. -/
def columnWeights (low hi : List V) (words : List Nat) : VM F (List V) :=
  marked .columns (low.length :: words) (low ++ hi) id (words.mapM fun w => do prod (low ++ (← eqIndexFactors hi w)))

/-- `pointer_link::bits_point`: the bits of `value` as field constants. -/
def bitsPoint (value vars : Nat) : VM F (List V) :=
  (List.range vars).mapM fun i => const (if value.testBit i then 1 else 0)

/-- `Layout::lift`: the table point of a segment point. -/
def lift (bitVars : Nat) (s : Seg) (pt : List V) : VM F (List V) := do
  return pt ++ (← bitsPoint s.sel (bitVars - s.vars))

/-! ## Claim batches -/

/-- `pointer_link::SegClaims`: the claims on one segment that share the values
`shared` of the block of variables from `lo`. `values` are the claimed values
and `weights x` computes each claim's weight `L_i~(x)` at a point `x` over the
free variables (`Weight::eval`: a point's `eq`, or a `Gather`). -/
structure SegClaims (F : ChallengeField) where
  seg : Seg
  lo : Nat
  shared : List V
  values : List V
  weights : List V → VM F (List V)
  /-- When the claims weigh words of a record, what `TransparentVm.Kind.runs` says of them: its parameters, and its values before `x`. -/
  runs : Option (List Nat × List V) := none

/-- What `SegClaims.runs` says of claims that weigh `n` words of each of `q` ports, those before the `e`-th at bit 0. -/
def wordRuns (e q n : Nat) (words : List Nat) (args : List V) : Option (List Nat × List V) := some (e :: q :: n :: words, args)

/-- `SegClaims::free_vars`. -/
def SegClaims.freeVars (g : SegClaims F) : Nat := g.seg.vars - g.shared.length

/-- `SegClaims::point`: the segment point of a point over the free variables. -/
def SegClaims.point (g : SegClaims F) (free : List V) : List V := free.take g.lo ++ g.shared ++ free.drop g.lo

/-- `SegClaims::target`: `Σ_i β^i v_i`. -/
def SegClaims.target (g : SegClaims F) (beta : V) : VM F V := horner g.values beta

/-- `SegClaims::weight_eval`: `Σ_i β^i L_i~(x)`. -/
def SegClaims.weightEval (g : SegClaims F) (beta : V) (x : List V) : VM F V :=
  let steps := do horner (← g.weights x) beta
  match g.runs with
  | none => steps
  | some (params, args) => marked .runs params (args ++ x ++ [beta]) (fun v => [v]) steps

/-- `PointerLinkCo::verify_batch_in`: the batching challenge, the degree-2
sum-check over the free variables, the segment's value at its end and the
check `reduced + value · W~(x) = 0`. Returns the table claim. -/
def verifyBatch (bitVars : Nat) (g : SegClaims F) : VM F (List V × V) := do
  let beta ← challenge
  let (x, reduced) ← verifyRounds (← g.target beta) g.freeVars 2
  let value ← recv1
  assertZero (← add reduced (← mul value (← g.weightEval beta x)))
  return (← lift bitVars g.seg (g.point x), value)

/-! ## The verifier's parts -/

/-- `pointer_link::Coins` before the row coins: the bit point `τ_b`, the one `γ`
whose power `c` weighs coordinate `c`, and per host its row point `τ_k`, weight `μ_k` and one mirror
weight `α` per chunk. -/
structure Coins where
  tauB : List V
  gamma : V
  tau : List (List V)
  mu : List V
  alpha : List (List V)

/-- `PointerLinkCo::bind` for a bound link: with shared batches the word
`PLSGB001` (`SemVmLabels.pointerLinkSharedWord`), then the draws. -/
def bind (L : Link) : VM F Coins := do
  if L.shared then
    absorbConst SemVmLabels.pointerLinkSharedWord
  let tauB ← challenges 6
  let gamma ← challenge
  let mut tau := []
  let mut mu := []
  let mut alpha := []
  for h in L.hosts do
    tau := tau ++ [← challenges h.rowVars]
    mu := mu ++ [← challenge]
    alpha := alpha ++ [← challenges L.widths.length]
  return { tauB, gamma, tau, mu, alpha }

/-- `x^n`, for `n` at least one. -/
def power (x : V) (n : Nat) : VM F V := (List.range (n - 1)).foldlM (fun acc _ => mul acc x) x

/-- `PointerLinkCo::entry_eval`: `M~(r)` from the parts' sent values `tVals`,
each weighted by its selector `eq(r_≥w_k, first_k >> w_k)`
(`LinkTarget::part_selectors`), and for an indexed target
`γ^nc Σ_{b < w} eq(τ_b, b) r_b`. -/
def entryEval (L : Link) (c : Coins) (tVals r : List V) : VM F V := do
  let mut terms := []
  for ((p, first), k) in (L.parts.zip L.placement.2).zipIdx do
    let sel ← eqIndexFactors (r.drop p.entryVars) (first >>> p.entryVars)
    terms := terms ++ [← prod (tVals.getD k 0 :: sel)]
  if L.indexed then
    let eqB ← eqTable c.tauB
    terms := terms ++ [← mul (← power c.gamma L.ncols) (← dot eqB r)]
  sum terms

/-- Per column of a part, `eq(column_point_c, x)`: `eq` of `TargetPart::column_point`, whose coordinates are `τ_b` and then the bits
of the column's word in the slot and above the entries. -/
def columnPoints (c : Coins) (p : Part) (x : List V) : VM F (List V) := do
  let low ← eqFactors c.tauB (x.take 6)
  columnWeights low (x.drop 6) (p.columns.map p.word)

/-- `Σ_c γ^c eq(column_point_c, x)`, the weight of a part's one claim: its columns' weights (`columnPoints`) combined by the powers of
`γ`. One structured operation (`TransparentVm.Kind.runs`). -/
def columnsWeight (c : Coins) (p : Part) (x : List V) : VM F V :=
  let words := p.columns.map p.word
  marked .runs (0 :: 0 :: words.length :: words) (c.tauB ++ x ++ [c.gamma]) (fun v => [v]) do
    horner (← columnPoints c p x) c.gamma

/-- `PointerLinkCo::target_claims`: per part, one claim at the part's entry
point `r_<w_k`: its columns, combined by the powers of `γ`. -/
def targetClaims (L : Link) (c : Coins) (r tVals : List V) : List (SegClaims F) :=
  L.parts.zipIdx.map fun (p, k) =>
    { seg := p.seg, lo := p.slotVars, shared := r.take p.entryVars, values := [tVals.getD k 0],
      weights := fun x => do return [← columnsWeight c p x] }

/-- `pointer_link::mirror_pi` of each chunk's part of `r`:
`π_w(x) = Π_h x_h (1 + x_h)`. -/
def chunkPis (L : Link) (r : List V) : VM F (List V) :=
  L.widths.zipIdx.mapM fun (wi, i) => do
    let ri := (r.drop (L.chunkShift i)).take wi
    prod (← ri.mapM fun x => do mul x (← lin 1 [(x, 1)]))

/-- `PointerLinkCo::row_target`: `access + λ₂ rv + λ live Σ_i α_i π(r_i)` with
`live` the sum of the first `P` entries of the `eq` table of the row point's
port variables. `pis` is `chunkPis`. -/
def rowTarget (h : Host) (tau alpha pis : List V) (lambda lambda2 access rv : V) : VM F V := do
  let live ← sum ((← eqTable (tau.take h.portVars)).take h.ports.length)
  let oh ← dot alpha pis
  lin 0 [(access, 1), (← mul rv lambda2, 1), (← mul (← mul lambda live) oh, 1)]

/-- `PointerLinkCo::row_summand`: from the row values `v = [en, val, chunk..,
mirror..]`, `val` the coordinates combined by the powers of `γ`,
`μ en (Π_i chunk_i + λ₂ val) + λ Σ_i α_i chunk_i mirror_i`. -/
def rowSummand (L : Link) (mu : V) (alpha : List V) (lambda lambda2 : V) (v : List V) : VM F V := do
  let d := L.widths.length
  let chunk := (v.drop 2).take d
  let mirror := v.drop (2 + d)
  let oh ← dot (← (chunk.zip mirror).mapM fun (a, b) => mul a b) alpha
  let inner ← add (← prod chunk) (← mul (v.getD 1 0) lambda2)
  add (← mul (← mul (v.getD 0 0) inner) mu) (← mul oh lambda)

/-- Per column `col < n` of the ports' words, `Σ_p π_p eq(word_p,col, high)`: `words` has those of each port and `π` its `eq` of the
port. -/
def portColumns (n : Nat) (words : List (List Nat)) (eqPi high : List V) : VM F (List V) := do
  let used := words.flatten.eraseDups
  -- One `eq` product per word the ports name, or the table of `high` when that is cheaper.
  let wordEq : List (Nat × V) ←
    if used.length * high.length ≤ 2 ^ high.length then
      wordProducts high used
    else do
      let table ← eqTable high
      pure (used.map fun w => (w, table.getD w 0))
  (List.range n).mapM fun col => dot eqPi (words.map fun ws => (wordEq.lookup (ws.getD col 0)).getD 0)

/-- `eq(low, x_<6) Σ_c γ^c Σ_p π_p eq(word_pc, x_≥6)`, the weight of a claim on words of a host's ports (`Gather::eval`): `words` has
those of each port, `π` its `eq` of the port, and `low` is zero for the `en` words and `τ_b` for the coordinates. One structured
operation (`TransparentVm.Kind.runs`). -/
def portsWeight (c : Coins) (en : Bool) (words : List (List Nat)) (eqPi x : List V) : VM F V :=
  let n := (words.headD []).length
  marked .runs ((if en then 1 else 0) :: words.length :: n :: words.flatten) (c.tauB ++ eqPi.take words.length ++ x ++ [c.gamma])
    (fun v => [v]) do
    let cols ← portColumns n words eqPi (x.drop 6)
    let low ← (if en then eqIndexFactors (x.take 6) 0 else eqFactors c.tauB (x.take 6))
    prod ((← horner cols c.gamma) :: low)

/-- `PointerLinkCo::row_claims`: the claims the row side of host `h` leaves at
its row point `(π, ρ)`, from the row values.

On the host at `ρ`: `en`, and the coordinates combined by the powers of `γ`,
each the `Gather` of the ports' words with the weights `eq(π, port)`
(`portsWeight`).

On the pointer segment at `(π, ρ)`: each chunk's two forms, at the points
`r_i` and `1 + r_i` followed by the bits of the chunk's offset. -/
def rowClaims (L : Link) (c : Coins) (h : Host) (r point vals : List V) : VM F (SegClaims F × SegClaims F) := do
  let d := L.widths.length
  let eqPi ← eqTable (point.take h.portVars)
  let host : SegClaims F :=
    { seg := h.seg, lo := h.strideVars, shared := point.drop h.portVars, values := vals.take 2,
      weights := fun x => do
        return [← portsWeight c true (h.ports.map fun p => [p.enWord]) eqPi x, ← portsWeight c false (h.ports.map Port.coordWords) eqPi x] }
  let chunk := (vals.drop 2).take d
  let mirror := vals.drop (2 + d)
  let ptr : SegClaims F :=
    { seg := h.ptrSeg, lo := 6, shared := point, values := (chunk.zip mirror).flatMap fun (a, b) => [a, b],
      weights := fun x => do
        let mut out := []
        for (wi, i) in L.widths.zipIdx do
          let ri := (r.drop (L.chunkShift i)).take wi
          let tail ← eqIndexFactors (x.drop wi) (L.chunkOffset i >>> wi)
          let tail ← if tail.isEmpty then pure [] else do pure [← prod tail]
          let direct ← prod ((← eqFactors ri (x.take wi)) ++ tail)
          let mirrored ← prod ((← (ri.zip (x.take wi)).mapM fun (a, b) => add a b) ++ tail)
          out := out ++ [direct, mirrored]
        return out }
  return (host, ptr)

/-- `pointer_link::shared::verify`: one ragged degree-2 sum-check for the claims
of every segment: the parts, then each host's host segment and pointer segment.
Each segment has its own batching challenge (drawn first) and its own mixing
challenge, drawn at the round where as many variables remain as the segment has
free; its target enters the running claim there. The rounds end at
`Σ value · mix · W~(x_suffix)`. -/
def sharedVerify (L : Link) (segs : List (SegClaims F)) : VM F (List (List V × V)) := do
  let n := segs.foldl (fun acc g => max acc g.freeVars) 0
  let coins ← challenges segs.length
  let mut mixes : List (Nat × V) := []
  let mut claim ← const 0
  let mut point := []
  for i in List.range (n + 1) do
    for (g, j) in segs.zipIdx do
      if n - g.freeVars == i then
        let mix ← challenge
        mixes := (j, mix) :: mixes
        claim ← add claim (← mul (← g.target (coins.getD j 0)) mix)
    if i < n then
      let msg ← recv 2
      let r ← challenge
      point := point ++ [r]
      claim ← reduceRound 2 claim msg r
  let fin ← recv segs.length
  let mut claims := []
  for (g, j) in segs.zipIdx do
    let value := fin.getD j 0
    let x := point.drop (n - g.freeVars)
    let weight ← mul ((mixes.lookup j).getD 0) (← g.weightEval (coins.getD j 0) x)
    claim ← add claim (← mul value weight)
    claims := claims ++ [(← lift L.bitVars g.seg (g.point x), value)]
  assertZero claim
  return claims

/-- A host's `live Σ_i α_i π(r_i)` (`PointerLinkCo::row_mirror_target` without
`λ`): `live` the sum of the first `P` entries of the `eq` table of its row
point's port variables. `pis` is `chunkPis`. -/
def rowMirrorTarget (h : Host) (tau alpha pis : List V) : VM F V := do
  let live ← sum ((← eqTable (tau.take h.portVars)).take h.ports.length)
  mul live (← dot alpha pis)

/-- `PointerLinkCo::shared_row_scale`: what multiplies a host's row summand at
the end of the one row sum-check, `eq(τ_k, point_<n) Π_{j ≥ n} (1 + point_j)`
with `n` the host's row variables: the host's `eq` stands on the zero suffix of
the variables it does not have. -/
def sharedRowScale (tau point : List V) : VM F (List V) := do
  return (← eqFactors tau (point.take tau.length)) ++ (← (point.drop tau.length).mapM fun x => lin 1 [(x, 1)])

/-! ## The verifier -/

/-- `PointerLinkCo::verify_in` without shared rounds: a claim batch a part, the
hosts' shares, and per host its own row sum-check and its two claim batches. -/
def verifySeparate (L : Link) : VM F Unit := do
  let c ← bind L
  let d := L.widths.length
  let rv ← recv1
  let (r, reduced) ← verifyRounds rv L.entryVars 2
  let tVals ← recv L.parts.length
  let access ← recv1
  let mR ← entryEval L c tVals r
  assertZero (← add reduced (← mul access mR))
  let mut claims := []
  for g in targetClaims L c r tVals do
    claims := claims ++ [← verifyBatch L.bitVars g]
  let shares ← L.hosts.mapM fun _ => recv 2
  assertZero (← sum (access :: shares.map (·.getD 0 0)))
  assertZero (← sum (rv :: shares.map (·.getD 1 0)))
  -- `PointerLinkCo::draw_row_coins`: after every host's shares.
  let lambda ← challenge
  let lambda2 ← challenge
  let pis ← chunkPis L r
  for ((h, share), k) in (L.hosts.zip shares).zipIdx do
    let (tau, mu, alpha) := (c.tau.getD k [], c.mu.getD k 0, c.alpha.getD k [])
    let target ← rowTarget h tau alpha pis lambda lambda2 (share.getD 0 0) (share.getD 1 0)
    let (point, reduced) ← verifyRounds target h.rowVars L.rowDegree
    let vals ← recv (2 + 2 * d)
    let summand ← rowSummand L mu alpha lambda lambda2 vals
    assertZero (← add reduced (← prod (summand :: (← eqFactors tau point))))
    let (host, ptr) ← rowClaims L c h r point vals
    claims := claims ++ [← verifyBatch L.bitVars host]
    claims := claims ++ [← verifyBatch L.bitVars ptr]
  for (pt, value) in claims do
    «export» (pt ++ [value])

/-- `PointerLinkCo::verify_in` with shared rounds: `λ, λ₂` after `access`; one
row sum-check for all hosts; per host its row values and its term of the final
check; the check; one claim batch for every segment. -/
def verifyShared (L : Link) : VM F Unit := do
  let c ← bind L
  let d := L.widths.length
  let rv ← recv1
  let (r, reduced) ← verifyRounds rv L.entryVars 2
  let tVals ← recv L.parts.length
  let access ← recv1
  let mR ← entryEval L c tVals r
  assertZero (← add reduced (← mul access mR))
  -- `PointerLinkCo::draw_row_coins`: after `access` and `rv`; the hosts send no shares.
  let lambda ← challenge
  let lambda2 ← challenge
  let pis ← chunkPis L r
  let mirrors ← L.hosts.zipIdx.mapM fun (h, k) => rowMirrorTarget h (c.tau.getD k []) (c.alpha.getD k []) pis
  let target ← lin 0 [(access, 1), (← mul rv lambda2, 1), (← mul lambda (← sum mirrors), 1)]
  let rowVars := L.hosts.foldl (fun acc h => max acc h.rowVars) 0
  let (point, reduced) ← verifyRounds target rowVars L.rowDegree
  let mut terms := [reduced]
  let mut segs := targetClaims L c r tVals
  for (h, k) in L.hosts.zipIdx do
    let (tau, mu, alpha) := (c.tau.getD k [], c.mu.getD k 0, c.alpha.getD k [])
    let vals ← recv (2 + 2 * d)
    let summand ← rowSummand L mu alpha lambda lambda2 vals
    terms := terms ++ [← prod (summand :: (← sharedRowScale tau point))]
    let (host, ptr) ← rowClaims L c h r (point.take h.rowVars) vals
    segs := segs ++ [host, ptr]
  assertZero (← sum terms)
  for (pt, value) in ← sharedVerify L segs do
    «export» (pt ++ [value])

/-- `PointerLinkCo::verify_in` in the transparent mode for the shape `L`,
after the run's counter word. It ends by exporting the table claims. -/
def verify (L : Link) : VM F Unit := if L.shared then verifyShared L else verifySeparate L

/-- The `pointer_link` family of `TransparentEmit.families`. -/
def family (ps : List Nat) : Option (VM F Unit) := (parse ps).map verify

-- Two parts of 4 and 8 entries: the larger is placed first, and the 12 entries
-- take 4 variables.
#guard (Link.placement { (default : Link) with
  parts := [{ (default : Part) with entryVars := 2 }, { (default : Part) with entryVars := 3 }] }) == (4, [8, 0])

end PanZk.Zkvm.TransparentLinks
