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

def isCommittedCol : EmitColumn → Bool
  | .committed _ => true
  | _ => false

def isPubCol : EmitColumn → Bool
  | .pubCol _ => true
  | _ => false

/-- `protocol::deferred_ok`: strictly increasing public columns. -/
def deferredOk (d : CanonicalDescriptor) (deferred : List (Nat × Nat)) : Bool :=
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
  | zeroDen (bus : Nat)
  | unbalanced (buses : List Nat)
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

/-- One table's GKR and leaf check: the roots of its terms, and the claims. -/
def gkrV (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (alpha : F) (bp : List F) (ti : Nat) (s : σ) :
    Except Err ((List ((Nat × Nat) × (F × F)) × List (Claim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let tms := termsOf d ti
  let K := tms.length
  let (top, s) ← ch.recv s labelTop (4 * K)
  let (mu, s) ← ch.draw s
  let ((leaves, pt), s) ← gkrLayers ι ch ti K (t.logRows - 1) 1 (line top mu K) [mu] s
  let refs := refsOf t (tms.flatMap (fun bk => termNames (termAt d bk)))
  let ((value, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  if (tms.zipIdx.all (fun (bk, i) =>
      decide (leaf ι (termAt d bk) alpha bp (envOf t value) = leaves.getD i (zero, zero)))) then
    .ok ((tms.zip (roots top K), cls), s)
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

/-- Bus balance: the first bus with a zero denominator, else every bus whose numerator is
nonzero. -/
def balance (rootOf : Nat → Nat → F × F) (bs : List (List Term)) : Except Err Unit :=
  let fr := bs.zipIdx.map (fun (b, bi) => (bi, fracFold ((List.range b.length).map (rootOf bi))))
  match fr.find? (fun (_, f) => f.2 = zero) with
  | some (bi, _) => .error (.zeroDen bi)
  | none =>
    let ub := (fr.filter (fun (_, f) => f.1 ≠ zero)).map Prod.fst
    if ub.isEmpty then .ok () else .error (.unbalanced ub)

/-- **`verify_deferring`.** On success, the evaluation claims left for the commitment scheme. -/
def verify (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (s : σ) : Except Err (List (Claim F)) := do
  if !deferredOk d deferred then throw .deferred
  let s ← blobs ch (commitTables d) s
  let (alpha, s) ← ch.draw s
  let (beta, s) ← ch.draw s
  let bp := powers beta (maxArity d)
  let (zcl, s) ← mapM' (zerocheckV ι ch d pub deferred) (zcTables d) s
  let (gk, s) ← mapM' (fun ti s => do
      let ((rs, cls), s) ← gkrV ι ch d pub deferred alpha bp ti s
      .ok ([(rs, cls)], s)) (gkrTables d) s
  ch.finish s
  let rts := gk.flatMap Prod.fst
  let rootOf : Nat → Nat → F × F := fun bi k =>
    match rts.find? (fun (bk, _) => bk == (bi, k)) with
    | some (_, r) => r
    | none => (zero, zero)
  balance rootOf (buses d)
  .ok (zcl ++ gk.flatMap Prod.snd)

end Verifier

end Dsig.Piop.Verifier
