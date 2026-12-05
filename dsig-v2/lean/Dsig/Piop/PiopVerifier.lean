/-
# `Dsig.Piop.PiopVerifier` — the `dsig-piop` verifier, step for step

`crates/dsig-piop/src/verifier.rs::verify_deferring` over a `CanonicalDescriptor`, written once
against an abstract channel (`Chan`): a channel delivers prover messages and challenges.

* `interactive P`: the interactive verifier. The prover `P` is any function of the challenges
  drawn so far and the index of the message; challenges come from a tuple. This is the verifier
  `Dsig.Piop.PiopSound` is about.
* `Dsig.Piop.PiopFs.fsChan` (`PiopFs.lean`): the Fiat-Shamir channel over proof bytes, the Rust
  `Reader` and `Transcript`, used by the differential KAT against the Rust verifier.

The schedule is `protocol::Schedule::new`: committed tables, then one zerocheck per table with a
gate (gates in descriptor order), then one fractional-sum GKR per table with a bus term (terms in
bus order: LogUp pulls, LinMem buses, Before bounds, as `ir/loader.rs` pushes them), then bus
balance. Tables and columns are resolved by name to their first index, as the loader does (a
validated descriptor has unique names).

The model is the Rust verifier on descriptors `validateDescriptor` accepts (the only ones the
loader builds). On others it is total where the Rust is not: a missing name resolves to an
index past the end, a LinMem op other than `push` reads as a pop, and short message lists read
as zeros through `getD`. The KAT (`PiopKat.lean`) is the evidence on real descriptors;
`interactive` has no commitments, statement binding or trailing-byte check, which carry no
soundness content.
-/
import Dsig.Piop.TwistInterp
import Dsig.Piop.TwistZeroCheck
import Dsig.Ir.UnifiedSatAndDcbor

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps

set_option autoImplicit false

/-! ## 1. Schedule -/

def tableIdx (d : CanonicalDescriptor) (name : String) : Nat :=
  d.tables.findIdx (fun t => t.name == name)

def colIdx (t : EmitTable) (name : String) : Nat :=
  t.columns.findIdx (fun c => c.name == name)

mutual
def exprNames : EmitExpr → List String
  | .col n => [n]
  | .const _ => []
  | .add xs => exprListNames xs
  | .mul xs => exprListNames xs
  | .sub a b => exprNames a ++ exprNames b
  | .neg a => exprNames a
  | .pow a _ => exprNames a

def exprListNames : List EmitExpr → List String
  | [] => []
  | e :: es => exprNames e ++ exprListNames es
end

/-- The sorted, deduplicated indices of the columns `names` refer to (`refs`). -/
def refsOf (t : EmitTable) (names : List String) : List Nat :=
  (List.range t.columns.length).filter (fun c => (names.map (colIdx t)).contains c)

/-- A bus term: a table, a numerator and a tuple (`ir::BusTerm`). -/
structure Term where
  table : Nat
  num : EmitExpr
  tuple : List EmitExpr

/-- The source terms of a LogUp pull, in order, then its target term. -/
def pullTerms (d : CanonicalDescriptor) (p : EmitLogUpPull) : List Term :=
  p.sources.map (fun s => ⟨tableIdx d s.table, s.selector, s.tuple⟩) ++
    [⟨tableIdx d p.target, .neg (.col p.multiplicity), p.targetTuple⟩]

/-- The buses as `ir/loader.rs` builds them. -/
def buses (d : CanonicalDescriptor) : List (List Term) :=
  d.logupPulls.map (pullTerms d) ++
  d.linmemBuses.map (fun b => b.terms.map (fun tm =>
      ⟨tableIdx d tm.table, if tm.op == "push" then tm.multiplicity else .neg tm.multiplicity,
       tm.tuple⟩)) ++
  d.beforeBounds.map (fun bb =>
      [⟨tableIdx d bb.table, bb.selector, [.sub (.sub bb.upper bb.lower) (.const 1)]⟩,
       ⟨tableIdx d bb.rangeTable, .neg (.col bb.multiplicity), [.col bb.rangeColumn]⟩])

/-- The gates of table `ti`, in descriptor order. -/
def gatesOf (d : CanonicalDescriptor) (ti : Nat) : List EmitPolyGate :=
  d.polyGates.filter (fun g => tableIdx d g.table == ti)

/-- The `(bus, term)` pairs located on table `ti`, in bus order. -/
def termsOf (d : CanonicalDescriptor) (ti : Nat) : List (Nat × Nat) :=
  ((buses d).zipIdx.map (fun (b, bi) =>
    (b.zipIdx.filter (fun (tm, _) => tm.table == ti)).map (fun (_, k) => (bi, k)))).flatten

def termAt (d : CanonicalDescriptor) (bk : Nat × Nat) : Term :=
  ((buses d).getD bk.1 []).getD bk.2 ⟨0, .const 0, []⟩

def termNames (tm : Term) : List String := exprNames tm.num ++ exprListNames tm.tuple

/-- The widest tuple (`protocol::max_arity`). -/
def maxArity (d : CanonicalDescriptor) : Nat :=
  ((buses d).flatten.map (fun tm => tm.tuple.length)).foldr max 0

/-- Most buses (`ir/loader.rs::MAX_BUSES`): distinct bus indices in `Fp61`. -/
def maxBuses : Nat := 2 ^ 20

/-- The term variables of a table with `k` bus terms (`protocol::term_vars`): `ceil(log2 k)`. -/
def termVars (k : Nat) : Nat := Nat.log2 k.nextPowerOfTwo

def isCommittedCol : EmitColumn → Bool
  | .committed _ => true
  | _ => false

def isPubCol : EmitColumn → Bool
  | .pubCol _ => true
  | _ => false

/-! ### Eval checks (`protocol::Schedule::evals`) -/

/-- Every eval term with its check's index, in check then term order. -/
def evalTermsAll (d : CanonicalDescriptor) : List (Nat × EmitEvalTerm) :=
  d.evalChecks.zipIdx.flatMap (fun (c, ci) => c.terms.map (fun tm => (ci, tm)))

/-- The eval terms whose polynomial `V` lives on table `ti`, in check then term order
(`EvalTable::groups` without the grouping by value expression: the verifier's final value is the
same sum, regrouped). -/
def evalTermsOf (d : CanonicalDescriptor) (ti : Nat) : List (Nat × EmitEvalTerm) :=
  (evalTermsAll d).filter (fun ct => tableIdx d ct.2.poly.table == ti)

/-- The tables with an eval term, in table order. -/
def evalTables (d : CanonicalDescriptor) : List Nat :=
  (List.range d.tables.length).filter (fun ti => !(evalTermsOf d ti).isEmpty)

/-- The table an eval polynomial reads. -/
def evalTable (d : CanonicalDescriptor) (p : EmitEvalPoly) : EmitTable :=
  d.tables.getD (tableIdx d p.table) ⟨"", 0, []⟩

/-- Column `name` of `t` (a missing name reads as a committed column, which the fixed reading
below reads as zero). -/
def colOf (t : EmitTable) (name : String) : EmitColumn :=
  t.columns.getD (colIdx t name) (.committed "")

/-- A preprocessed column's entry at row `j` as a natural number (`Fp::value`): the exponent an
eval polynomial's row carries. -/
def fixedNat : EmitColumn → Nat → Nat
  | .preprocessedIndex _ => fun j => (Fp61.ofNat j).val
  | .preprocessedValues _ vs => fun j => (Fp61.ofNat (vs.getD j 0)).val
  | _ => fun _ => 0

/-- `protocol::factor_reads_deferred`: some eval term's factor reads a deferred column. -/
def factorReadsDeferred (d : CanonicalDescriptor) (deferred : List (Nat × Nat)) : Bool :=
  (evalTermsAll d).any (fun ct => match ct.2.factor with
    | none => false
    | some f => (exprNames f.value).any (fun n =>
        deferred.contains (tableIdx d f.table, colIdx (evalTable d f) n)))

/-- `protocol::deferred_ok`: strictly increasing public columns, none read by an eval term's
factor. -/
def deferredOk (d : CanonicalDescriptor) (deferred : List (Nat × Nat)) : Bool :=
  !factorReadsDeferred d deferred &&
  (deferred.zip deferred.tail).all (fun (a, b) => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) &&
  deferred.all (fun (ti, ci) => match d.tables[ti]? with
    | some t => match t.columns[ci]? with
      | some c => isPubCol c
      | none => false
    | none => false)

/-- `protocol::is_sent`: committed columns and deferred public ones. -/
def isSent (t : EmitTable) (deferred : List (Nat × Nat)) (ti ci : Nat) : Bool :=
  match t.columns[ci]? with
  | some (.committed _) => true
  | some (.pubCol _) => deferred.contains (ti, ci)
  | _ => false

/-! ## 2. Field-side evaluation -/

section Eval

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

mutual
def evalF (env : String → F) : EmitExpr → F
  | .col n => env n
  | .const v => ι (Fp61.ofNat v)
  | .add xs => evalFAdd env xs
  | .mul xs => evalFMul env xs
  | .sub a b => sub (evalF env a) (evalF env b)
  | .neg a => neg (evalF env a)
  | .pow a k => ringPow (evalF env a) k

def evalFAdd (env : String → F) : List EmitExpr → F
  | [] => zero
  | e :: es => add (evalF env e) (evalFAdd env es)

def evalFMul (env : String → F) : List EmitExpr → F
  | [] => one
  | e :: es => mul (evalF env e) (evalFMul env es)
end

/-- `[1, x, x^2, …]`, `n` entries (`protocol::powers`). -/
def powers (x : F) : Nat → List F
  | 0 => []
  | n + 1 => one :: (powers x n).map (mul x)

/-- `poly::eq_eval`: `Π (a b + (1 - a)(1 - b))`. -/
def eqPt : List F → List F → F
  | a :: as, b :: bs => mul (add (mul a b) (mul (sub one a) (sub one b))) (eqPt as bs)
  | _, _ => one

/-- `sum_j gamma^j g_j`. -/
def gateComb (gs : List EmitPolyGate) (gp : List F) (env : String → F) : F :=
  ((gs.zip gp).map (fun (g, p) => mul p (evalF ι env g.expr))).foldr add zero

/-- `protocol::bus_alpha`: `alpha - bus_pow * b`, separating buses by index `b`. -/
def busAlpha (alpha busPow : F) (b : Nat) : F :=
  sub alpha (mul busPow (ι (Fp61.ofNat b)))

/-- `protocol::leaf`: `(numerator, alpha - sum_k beta^k tuple_k)`. -/
def leaf (tm : Term) (alpha : F) (bp : List F) (env : String → F) : F × F :=
  (evalF ι env tm.num,
   sub alpha (((tm.tuple.zip bp).map (fun (e, b) => mul b (evalF ι env e))).foldr add zero))

/-- A preprocessed or public column's table, read at row `j` (`ColumnKind::Preprocessed`
columns and `cols[ti][c]`). -/
def fixedTable (pub : TableAssignment) (t : EmitTable) : EmitColumn → Nat → F
  | .preprocessedIndex _ => fun j => ι (Fp61.ofNat j)
  | .preprocessedValues _ vs => fun j => ι (Fp61.ofNat (vs.getD j 0))
  | .pubCol n => fun j => ι (pub t.name n j)
  | .committed _ => fun _ => zero

/-- `eval_poly_at`: `Σ_rows weight · value · rho^exponent` of a factor polynomial, read from the
public and preprocessed columns. -/
def factorAt (pub : TableAssignment) (d : CanonicalDescriptor) (p : EmitEvalPoly) (rho : F) : F :=
  let t := evalTable d p
  sumTo (fun j => mul (mul (fixedTable ι pub t (colOf t p.weight) j)
      (evalF ι (fun n => fixedTable ι pub t (colOf t n) j) p.value))
    (ringPow rho (fixedNat (colOf t p.exponent) j))) (2 ^ t.logRows)

/-- A term's factor at `rho`: `1` when it has none. -/
def factorOpt (pub : TableAssignment) (d : CanonicalDescriptor) : Option EmitEvalPoly → F → F
  | none, _ => one
  | some p, rho => factorAt ι pub d p rho

/-- `protocol::eval_weights` for one term `(c, tm)`: row `j` weighs
`cw[c] · F(rho) · rho^shift · coeff · rho^exponent(j) · weight(j)`. -/
def evalWeight (pub : TableAssignment) (d : CanonicalDescriptor) (rho : F) (cw : List F)
    (ct : Nat × EmitEvalTerm) : Nat → F :=
  let t := evalTable d ct.2.poly
  fun j => mul (mul (mul (cw.getD ct.1 zero) (factorOpt ι pub d ct.2.factor rho))
      (mul (ringPow rho ct.2.shift) (ι (Fp61.ofNat ct.2.coeff))))
    (mul (ringPow rho (fixedNat (colOf t ct.2.poly.exponent) j))
      (fixedTable ι pub t (colOf t ct.2.poly.weight) j))

/-- `logup.rs::layer_sum` over 4-tuples `(a, b, c, d)`. -/
def layerSum (vals : List F) (pw : List F) : Nat → F
  | 0 => zero
  | k + 1 =>
    add (layerSum vals pw k)
      (add (mul (pw.getD (2 * k) zero)
          (add (mul (vals.getD (4 * k) zero) (vals.getD (4 * k + 3) zero))
            (mul (vals.getD (4 * k + 1) zero) (vals.getD (4 * k + 2) zero))))
        (mul (pw.getD (2 * k + 1) zero)
          (mul (vals.getD (4 * k + 2) zero) (vals.getD (4 * k + 3) zero))))

/-- `logup.rs::verify`'s `line`: each 4-tuple's `(p, q)` on the line at `mu`. -/
def line (vals : List F) (mu : F) (K : Nat) : List (F × F) :=
  (List.range K).map (fun k =>
    (add (vals.getD (4 * k) zero) (mul mu (sub (vals.getD (4 * k + 1) zero) (vals.getD (4 * k) zero))),
     add (vals.getD (4 * k + 2) zero)
       (mul mu (sub (vals.getD (4 * k + 3) zero) (vals.getD (4 * k + 2) zero)))))

/-- The batched claim `sum_k lambda^{2k} p_k + lambda^{2k+1} q_k`. -/
def batchClaim (cl : List (F × F)) (pw : List F) : F :=
  (cl.zipIdx.map (fun ((p, q), k) =>
    add (mul (pw.getD (2 * k) zero) p) (mul (pw.getD (2 * k + 1) zero) q))).foldr add zero

/-- The roots `(v0 v3 + v1 v2, v2 v3)` of the top layer. -/
def roots (top : List F) (K : Nat) : List (F × F) :=
  (List.range K).map (fun k =>
    (add (mul (top.getD (4 * k) zero) (top.getD (4 * k + 3) zero))
      (mul (top.getD (4 * k + 1) zero) (top.getD (4 * k + 2) zero)),
     mul (top.getD (4 * k + 2) zero) (top.getD (4 * k + 3) zero)))

/-- The running fraction `N / D` of a bus's roots: `(n q + p d, d q)` from `(0, 1)`. -/
def fracFold (fs : List (F × F)) : F × F :=
  fs.foldl (fun (n, d) (p, q) => (add (mul n q) (mul p d), mul d q)) (zero, one)

end Eval

/-! ## 3. Channels -/

/-- Why the verifier rejected (`VerifyError`, with table and bus indices). -/
inductive Err where
  | deferred
  | parse (what : String)
  | zerocheck (table : Nat)
  | gkrLayer (table layer : Nat)
  | gkrLeaf (table : Nat)
  | zeroDen
  | unbalanced
  | evalSumcheck (table : Nat)
  | evalCheck
  deriving DecidableEq, Repr

/-- A source of prover messages and challenges. `recv σ label n` delivers `n` field elements
under transcript label `label`; `blob` a commitment; `finish` that nothing is left over. -/
structure Chan (F σ : Type) where
  recv : σ → List UInt8 → Nat → Except Err (List F × σ)
  blob : σ → Except Err σ
  draw : σ → Except Err (F × σ)
  finish : σ → Except Err Unit

/-- The state of the interactive channel: challenges drawn, challenges left, messages sent. -/
structure ISt (F : Type) where
  pre : List F
  rest : List F
  k : Nat

/-- The interactive channel: message `k` is `P pre k` for the challenges `pre` drawn before it
and must have the length the verifier expects; challenges are read off the tuple. -/
def interactive {F : Type} (P : List F → Nat → List F) : Chan F (ISt F) where
  recv s _ n :=
    let m := P s.pre s.k
    if m.length = n then .ok (m, { s with k := s.k + 1 }) else .error (.parse "length")
  blob s := .ok s
  draw s := match s.rest with
    | r :: rs => .ok (r, { s with pre := s.pre ++ [r], rest := rs })
    | [] => .error (.parse "challenges")
  finish _ := .ok ()

/-! ## 4. The verifier -/

/-- An evaluation claim on a sent column (`oracle::EvalClaim`). -/
structure Claim (F : Type) where
  table : Nat
  column : Nat
  point : List F
  value : F

def labelSumcheck : List UInt8 := "dsig-piop/sumcheck".toUTF8.toList
def labelEvals : List UInt8 := "dsig-piop/evals".toUTF8.toList
def labelTop : List UInt8 := "dsig-piop/gkr/top".toUTF8.toList
def labelLayer : List UInt8 := "dsig-piop/gkr/layer".toUTF8.toList
def labelEvalSum : List UInt8 := "dsig-piop/eval-check-sum".toUTF8.toList

section Verifier

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) {σ : Type} (ch : Chan F σ)

/-- The Rust sum-check nodes `domain_node(i) = i`. -/
def node (i : Nat) : F := ι (Fp61.ofNat i)

/-- `sumcheck::verify`: `rounds` rounds of `deg` values each; returns the point and the reduced
claim. -/
def sumcheckV (deg : Nat) : Nat → F → List F → σ → Except Err ((List F × F) × σ)
  | 0, c, pt, s => .ok ((pt, c), s)
  | n + 1, c, pt, s => do
    let (msg, s) ← ch.recv s labelSumcheck deg
    let (r, s) ← ch.draw s
    sumcheckV deg n (nodeNextRust (node ι) c msg r) (pt ++ [r]) s

/-- `read_evals`: the values of the columns `refs` of table `ti` at `pt` (a function of the
column index), and the claims on the sent ones. -/
def readEvals (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) (refs : List Nat) (pt : List F) (s : σ) :
    Except Err (((Nat → F) × List (Claim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let sentRefs := refs.filter (fun c => isSent t deferred ti c)
  let (vals, s) ← ch.recv s labelEvals sentRefs.length
  let sentVal : Nat → F := fun c => vals.getD (sentRefs.idxOf c) zero
  let value : Nat → F := fun c =>
    if isSent t deferred ti c then sentVal c
    else mle (fixedTable ι pub t (t.columns.getD c (.committed ""))) pt
  .ok ((value, sentRefs.map (fun c => ⟨ti, c, pt, sentVal c⟩)), s)

/-- The environment of table `t` given column values by index. -/
def envOf (t : EmitTable) (value : Nat → F) : String → F := fun n => value (colIdx t n)

/-- One table's zerocheck. -/
def zerocheckV (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) (s : σ) : Except Err (List (Claim F) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let gs := gatesOf d ti
  let (g, s) ← ch.draw s
  let gp := powers g gs.length
  let (tau, s) ← drawN t.logRows s
  let deg := (gs.map (fun g => exprDegree g.expr)).foldr max 0 + 1
  let ((pt, red), s) ← sumcheckV ι ch deg t.logRows zero [] s
  let refs := refsOf t (gs.flatMap (fun g => exprNames g.expr))
  let ((value, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  if red = mul (eqPt tau pt) (gateComb ι gs gp (envOf t value)) then .ok (cls, s)
  else .error (.zerocheck ti)
where
  drawN : Nat → σ → Except Err (List F × σ)
    | 0, s => .ok ([], s)
    | n + 1, s => do
      let (r, s) ← ch.draw s
      let (rs, s) ← drawN n s
      .ok (r :: rs, s)

/-- The GKR layers `m = 1 .. n-1` (`logup::verify`'s loop): from claims `cl` at `pt` on layer
`m`, to the leaf claims and point. -/
def gkrLayers (ti K : Nat) : Nat → Nat → List (F × F) → List F → σ →
    Except Err ((List (F × F) × List F) × σ)
  | 0, _, cl, pt, s => .ok ((cl, pt), s)
  | left + 1, m, cl, pt, s => do
    let (lam, s) ← ch.draw s
    let pw := powers lam (2 * K)
    let ((sp, red), s) ← sumcheckV ι ch 3 m (batchClaim cl pw) [] s
    let (vals, s) ← ch.recv s labelLayer (4 * K)
    if red = mul (eqPt pt sp) (layerSum vals pw K) then
      let (mu, s) ← ch.draw s
      gkrLayers ti K left (m + 1) (line vals mu K) (mu :: sp) s
    else .error (.gkrLayer ti m)

/-- One table's term-folded GKR and leaf check: the single root of its folded tree, and the claims. -/
def gkrV (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (alpha busPow : F) (bp : List F) (ti : Nat) (s : σ) :
    Except Err (((F × F) × List (Claim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let tms := termsOf d ti
  let tv := termVars tms.length
  let (top, s) ← ch.recv s labelTop 4
  let (mu, s) ← ch.draw s
  let ((leaves, pt), s) ← gkrLayers ι ch ti 1 (t.logRows + tv - 1) 1 (line top mu 1) [mu] s
  let rowPt := pt.take t.logRows
  let termPt := pt.drop t.logRows
  let refs := refsOf t (tms.flatMap (fun bk => termNames (termAt d bk)))
  let ((value, cls), s) ← readEvals ι ch d pub deferred ti refs rowPt s
  let leafAt : Nat → F × F := fun i =>
    match tms[i]? with
    | some bk => leaf ι (termAt d bk) (busAlpha ι alpha busPow bk.1) bp (envOf t value)
    | none => (zero, one)
  let lp := sumTo (fun i => mul (eqTab termPt i) (leafAt i).1) (2 ^ tv)
  let lq := sumTo (fun i => mul (eqTab termPt i) (leafAt i).2) (2 ^ tv)
  if (lp, lq) = leaves.getD 0 (zero, zero) then
    .ok (((roots top 1).getD 0 (zero, zero), cls), s)
  else .error (.gkrLeaf ti)

/-- Run `f` over `xs`, collecting outputs. -/
def mapM' {α β : Type} (f : α → σ → Except Err (List β × σ)) : List α → σ → Except Err (List β × σ)
  | [], s => .ok ([], s)
  | x :: xs, s => do
    let (a, s) ← f x s
    let (b, s) ← mapM' f xs s
    .ok (a ++ b, s)

/-- The tables with a gate, and the tables with a bus term, in table order. -/
def zcTables (d : CanonicalDescriptor) : List Nat :=
  (List.range d.tables.length).filter (fun ti => !(gatesOf d ti).isEmpty)

def gkrTables (d : CanonicalDescriptor) : List Nat :=
  (List.range d.tables.length).filter (fun ti => !(termsOf d ti).isEmpty)

def commitTables (d : CanonicalDescriptor) : List Nat :=
  (List.range d.tables.length).filter (fun ti =>
    ((d.tables.getD ti ⟨"", 0, []⟩).columns.any isCommittedCol))

def blobs : List Nat → σ → Except Err σ
  | [], s => .ok s
  | _ :: ts, s => do let s ← ch.blob s; blobs ts s

/-- The eval sum-check's expected final value on table `ti`: `Σ_terms W~(pt) · value(vals)`. -/
def evalExpected (d : CanonicalDescriptor) (pub : TableAssignment) (rho : F) (cw : List F)
    (ti : Nat) (pt : List F) (value : Nat → F) : F :=
  ((evalTermsOf d ti).map (fun ct => mul (mle (evalWeight ι pub d rho cw ct) pt)
    (evalF ι (envOf (d.tables.getD ti ⟨"", 0, []⟩) value) ct.2.poly.value))).foldr add zero

/-- One eval table: the prover's sum, a degree-2 sum-check from it, the column values at its
point, and the final check. Returns the sum and the claims. -/
def evalTableV (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (rho : F) (cw : List F) (ti : Nat) (s : σ) : Except Err (List (F × List (Claim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let (sm, s) ← ch.recv s labelEvalSum 1
  let sum := sm.getD 0 zero
  let ((pt, red), s) ← sumcheckV ι ch 2 t.logRows sum [] s
  let refs := refsOf t ((evalTermsOf d ti).flatMap (fun ct => exprNames ct.2.poly.value))
  let ((value, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  if red = evalExpected ι d pub rho cw ti pt value then .ok ([(sum, cls)], s)
  else .error (.evalSumcheck ti)

/-- The eval phase, after every GKR: nothing when no table has an eval term; else `rho`, the
check weights `1, λ, λ², …` and each eval table. Returns the sum of the prover's sums and the
claims. -/
def evalPhaseV (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (s : σ) : Except Err ((F × List (Claim F)) × σ) :=
  if evalTables d = [] then .ok ((zero, []), s) else do
    let (rho, s) ← ch.draw s
    let (lam, s) ← ch.draw s
    let cw := powers lam d.evalChecks.length
    let (es, s) ← mapM' (evalTableV ι ch d pub deferred rho cw) (evalTables d) s
    .ok (((es.map Prod.fst).foldr add zero, es.flatMap Prod.snd), s)

/-- The eval checks hold at the challenge: the prover's sums add to zero. -/
def evalTotalOk (total : F) : Except Err Unit :=
  if total = zero then .ok () else .error .evalCheck

/-- Bus balance over all tables' folded roots: nonzero denominator and zero numerator. -/
def balance (tot : F × F) : Except Err Unit :=
  if tot.2 = zero then .error .zeroDen
  else if tot.1 ≠ zero then .error .unbalanced
  else .ok ()

/-- **`verify_deferring`.** On success, the evaluation claims left for the commitment scheme. -/
def verify (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (s : σ) : Except Err (List (Claim F)) := do
  if !deferredOk d deferred then throw .deferred
  if (buses d).length > maxBuses then throw (.parse "buses")
  let s ← blobs ch (commitTables d) s
  let (alpha, s) ← ch.draw s
  let (beta, s) ← ch.draw s
  let bp := powers beta (maxArity d)
  let busPow := ringPow beta (maxArity d)
  let (zcl, s) ← mapM' (zerocheckV ι ch d pub deferred) (zcTables d) s
  let (gk, s) ← mapM' (fun ti s => do
      let ((r, cls), s) ← gkrV ι ch d pub deferred alpha busPow bp ti s
      .ok ([(r, cls)], s)) (gkrTables d) s
  let ((total, ecl), s) ← evalPhaseV ι ch d pub deferred s
  ch.finish s
  evalTotalOk total
  balance (fracFold (gk.map Prod.fst))
  .ok (zcl ++ gk.flatMap Prod.snd ++ ecl)

/-! ## 5. Without eval checks the verifier is the one before them -/

theorem evalTables_nil (d : CanonicalDescriptor) (h : d.evalChecks = []) : evalTables d = [] := by
  simp [evalTables, evalTermsOf, evalTermsAll, h]

theorem factorReadsDeferred_nil (d : CanonicalDescriptor) (deferred : List (Nat × Nat))
    (h : d.evalChecks = []) : factorReadsDeferred d deferred = false := by
  simp [factorReadsDeferred, evalTermsAll, h]

/-- Without eval checks, `deferredOk` is `deferred_ok` before them. -/
theorem deferredOk_of_evalChecks_nil (d : CanonicalDescriptor) (deferred : List (Nat × Nat))
    (h : d.evalChecks = []) :
    deferredOk d deferred =
      ((deferred.zip deferred.tail).all (fun (a, b) => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))) &&
      deferred.all (fun (ti, ci) => match d.tables[ti]? with
        | some t => match t.columns[ci]? with
          | some c => isPubCol c
          | none => false
        | none => false)) := by
  simp only [deferredOk, factorReadsDeferred_nil d deferred h, Bool.not_false, Bool.true_and]

theorem evalPhaseV_nil (d : CanonicalDescriptor) (pub : TableAssignment)
    (deferred : List (Nat × Nat)) (s : σ) (h : d.evalChecks = []) :
    evalPhaseV ι ch d pub deferred s = .ok ((zero, []), s) := by
  simp [evalPhaseV, evalTables_nil d h]

/-- **Without eval checks the verifier is unchanged**: no challenge is drawn and no message read
after the GKRs, and the claims are the zerochecks' and the GKRs'. -/
theorem verify_of_evalChecks_nil (d : CanonicalDescriptor) (pub : TableAssignment)
    (deferred : List (Nat × Nat)) (s : σ) (h : d.evalChecks = []) :
    verify ι ch d pub deferred s = (do
      if !deferredOk d deferred then throw .deferred
      if (buses d).length > maxBuses then throw (.parse "buses")
      let s ← blobs ch (commitTables d) s
      let (alpha, s) ← ch.draw s
      let (beta, s) ← ch.draw s
      let bp := powers beta (maxArity d)
      let busPow := ringPow beta (maxArity d)
      let (zcl, s) ← mapM' (zerocheckV ι ch d pub deferred) (zcTables d) s
      let (gk, s) ← mapM' (fun ti s => do
          let ((r, cls), s) ← gkrV ι ch d pub deferred alpha busPow bp ti s
          .ok ([(r, cls)], s)) (gkrTables d) s
      ch.finish s
      balance (fracFold (gk.map Prod.fst))
      .ok (zcl ++ gk.flatMap Prod.snd)) := by
  have ok_bind : ∀ {α β : Type} (a : α) (f : α → Except Err β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [verify, evalPhaseV_nil ι ch d pub deferred _ h, evalTotalOk, ok_bind,
    ite_true, List.append_nil]

end Verifier

end Dsig.Piop.Verifier
