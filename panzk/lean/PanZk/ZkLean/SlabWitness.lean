/-
# PanZk.ZkLean.SlabWitness — untrusted: flatten a certificate into the ZkLean tables

Nothing here is trusted. `flatten env goal cert` walks a certificate graph (as
`PanZk.ZkLean.Prover.proveM` produces, or `CertGraph.ofTree` from a tree) and writes the three flat tables of
`PanZk.ZkLean.Flat`: hash-consed level and expression arenas, and one fact row per judgement,
substitution / lifting / abstraction step, context node, context lookup and iota-walk step, each
tagged with the kind it satisfies. Public rows (constant types, definition unfoldings, recursor
rules) and the expressions they mention are placed in the public prefixes.

The left side of a reduction step is typed by the step before it, so the tree of a certificate can be
exponentially larger than its graph. The walk visits a node once per context and computes its
judgement as handles into the expression table, where equality is equality of numbers and a
substitution costs one row per node it changes. It checks every side condition on those handles, and
one judgement is one row, whichever derivation reached it first. `flatten` drops the rows and entries the goal does not reach and then evaluates the row
programs on what it returns (`Flat.replay`). `proveFlat` runs the prover and `flatten` a few times:
the rows show which closed typings are derived again in many contexts (`Flat.repeats`), and the next
certificate binds those by a `let` around the proof.

`ZkLeanSlabEmit` writes the circuit (`SLBC` v2: one `UniformRowBlock` per table), its row
programs (`ZLPROG` v2, the layout a witness filler needs) and the tables of the example statement
(`ZLWIT` v1).
-/
import PanZk.ZkLean.SlabEmit
import PanZk.ZkLean.LeanProver

namespace PanZk.ZkLean.SlabEmit.Prover

open PanZk.ZkLean
open PanZk.ZkLean.Slab
open PanZk.ZkLean.Flat
open Dsig.Compiler.SlabCircuit

inductive Ref where
  | pub (i : Nat)
  | priv (i : Nat)
  | zero
  deriving BEq, Hashable, Repr, Inhabited

inductive Cell where
  | n (v : Nat)
  | r (x : Ref)
  deriving BEq, Hashable, Repr, Inhabited

/-- A public fact the statement asserts. -/
inductive PubSpec where
  | axTy (c : Nat) (us : List Level)
  | axConv (c : Nat) (us : List Level)
  | schema (r : Nat) (us : List Level) (k : Nat) (cus : List Level)
  deriving BEq, Hashable, Repr, Inhabited

/-- A typing `e : A` or an equation `a ≡ b : A` with its row, as expression handles. -/
structure TyR where
  row : Ref
  e : Nat
  A : Nat
  deriving Inhabited

structure EqR where
  row : Ref
  a : Nat
  b : Nat
  A : Nat
  deriving Inhabited

open PanZk.ZkLean.Prover (CertGraph TyNode ConvNode)

structure St where
  L : Array (Array Nat) := #[]
  /-- The level each entry of `L` denotes. -/
  lv : Array Level := #[]
  lmap : Std.HashMap (Nat × Nat × Nat) Nat := {}
  E : Array (Array Nat) := #[]
  emap : Std.HashMap (Array Nat) Nat := {}
  pubRows : Array (Array Cell) := #[]
  /-- Each public fact's row with its handles `a` and `b`. -/
  pubMap : Std.HashMap PubSpec (Ref × Nat × Nat) := {}
  priv : Array (Array Cell × Nat) := #[]
  opMemo : Std.HashMap (Nat × Nat × Nat × Nat × Nat) (Ref × Nat) := {}
  /-- Private fact rows by kind and cells. -/
  rowMemo : Std.HashMap (Nat × Array Cell) Ref := {}
  /-- Typing and conversion rows by class, context, sides and type: a second derivation of a
  judgement refers to the first one's row. -/
  factMemo : Std.HashMap (Nat × Ref × Nat × Nat × Nat) Ref := {}
  /-- Certificate nodes already walked, by position and context. -/
  tyDone : Std.HashMap (Nat × Ref) TyR := {}
  eqDone : Std.HashMap (Nat × Ref) EqR := {}
  /-- `false` while collecting the public facts, `true` once they are fixed. -/
  sealed : Bool := false
  wanted : Array PubSpec := #[]
  deriving Inhabited

abbrev M := StateT St (Except String)

/-- A kind of fact row by its place in `factKinds`. The place of a named kind is a closed term, looked up once. -/
structure Kind where
  idx : Option Nat

instance : Coe (List Atom) Kind := ⟨fun k => ⟨factKinds.idxOf? k⟩⟩

def kindIdx (k : Kind) : M Nat :=
  match k.idx with
  | some i => pure i
  | none => throw "unknown kind"

/-! ## Levels and expressions -/

def lvlVal (h : Nat) : M Nat := return ((← get).L.getD h #[]).getD 3 0

/-- The entry of a level constructor over the entries `a`, `b`. -/
def mkL (tag a b : Nat) : M Nat := do
  if let some h := (← get).lmap[(tag, a, b)]? then return h
  let va ← lvlVal a; let vb ← lvlVal b
  let s ← get
  let la := s.lv.getD a .zero; let lb := s.lv.getD b .zero
  let (v, l) := match tag with
    | 0 => (0, Level.zero)
    | 1 => (va + 1, .succ la)
    | 2 => (max va vb, .max la lb)
    | _ => (if vb = 0 then 0 else max va vb, .imax la lb)
  set { s with L := s.L.push #[tag, a, b, v], lv := s.lv.push l, lmap := s.lmap.insert (tag, a, b) s.L.size }
  return s.L.size

def lvlRow : Level → M Nat
  | .zero => mkL 0 0 0
  | .succ a => do mkL 1 (← lvlRow a) 0
  | .max a b => do let ha ← lvlRow a; let hb ← lvlRow b; mkL 2 ha hb
  | .imax a b => do let ha ← lvlRow a; let hb ← lvlRow b; mkL 3 ha hb
  | .param _ => throw "universe parameter in a closed statement"

def eField (h j : Nat) : M Nat := return ((← get).E.getD h #[]).getD j 0

/-- The range fields (`8`: loose bound variable range, `9`: one above the largest free
variable) of entry `h`. -/
def rangeOf (h : Nat) : M (Nat × Nat) := do
  let row := (← get).E.getD h #[]
  return (row.getD 8 0, row.getD 9 0)

/-- The expression entry with these first eight fields; `rng` and `fvb` follow from them. -/
def mkE (key : Array Nat) (rng fvb : Nat) : M Nat := do
  if let some h := (← get).emap[key]? then return h
  modifyGet fun s =>
    (s.E.size, { s with E := s.E.push ((key.push rng).push fvb), emap := s.emap.insert key s.E.size })

def mkBvar (i : Nat) : M Nat := mkE #[0, i, 0, 0, 0, 0, 0, 0] (i + 1) 0
def mkFvar (x : Nat) : M Nat := mkE #[1, x, 0, 0, 0, 0, 0, 0] 0 (x + 1)
def mkSort (l : Nat) : M Nat := mkE #[2, 0, 0, 0, 0, 0, l, 0] 0 0
def mkApp (f a : Nat) : M Nat := do
  let (rf, vf) ← rangeOf f; let (ra, va) ← rangeOf a
  mkE #[4, 0, f, a, 0, 0, 0, 0] (max rf ra) (max vf va)
/-- `λ` (`t = 5`) or `Π` (`t = 6`). -/
def mkBind (t A b : Nat) : M Nat := do
  let (rA, vA) ← rangeOf A; let (rb, vb) ← rangeOf b
  mkE #[t, 0, A, b, 0, 0, 0, 0] (max rA (rb - 1)) (max vA vb)
def mkLet (A v b : Nat) : M Nat := do
  let (rA, vA) ← rangeOf A; let (rv, vv) ← rangeOf v; let (rb, vb) ← rangeOf b
  mkE #[7, 0, A, v, b, 0, 0, 0] (max (max rA rv) (rb - 1)) (max (max vA vv) vb)
def mkProj (s i x : Nat) : M Nat := do
  let (r, v) ← rangeOf x
  mkE #[9, s, x, 0, 0, i, 0, 0] r v

def exprRow : Expr → M Nat
  | .bvar i => mkBvar i
  | .fvar x => mkFvar x
  | .sort u => do mkSort (← lvlRow u)
  | .const c us => do
    match us with
    | [] => mkE #[3, c, 0, 0, 0, 0, 0, 0] 0 0
    | [u] => do let l ← lvlRow u; mkE #[3, c, 0, 0, 0, 1, l, 0] 0 0
    | [u, v] => do let l ← lvlRow u; let m ← lvlRow v; mkE #[3, c, 0, 0, 0, 2, l, m] 0 0
    | _ => throw "constant with more than two universe arguments"
  | .app f a => do let hf ← exprRow f; let ha ← exprRow a; mkApp hf ha
  | .lam A b => do let hA ← exprRow A; let hb ← exprRow b; mkBind 5 hA hb
  | .forallE A b => do let hA ← exprRow A; let hb ← exprRow b; mkBind 6 hA hb
  | .letE A v b => do let hA ← exprRow A; let hv ← exprRow v; let hb ← exprRow b; mkLet hA hv hb
  | .lit (.natVal n) => mkE #[8, n, 0, 0, 0, 0, 0, 0] 0 0
  | .proj s i x => do mkProj s i (← exprRow x)

/-- The children `ch1`, `ch2`, `ch3` of entry `h`, which must have tag `t`. -/
def node (t h : Nat) (what : String) : M (Nat × Nat × Nat) := do
  let row := (← get).E.getD h #[]
  unless row.getD 0 99 = t do throw s!"{what}: expression tag {row.getD 0 99}, expected {t}"
  return (row.getD 2 0, row.getD 3 0, row.getD 4 0)

/-- The level entry of a sort. -/
def sortOf (h : Nat) (what : String) : M Nat := do
  let _ ← node 2 h what
  eField h 6

def same (a b : Nat) (what : String) : M Unit := unless a = b do throw s!"{what} differ"

/-! ## Rows -/

def cells (cls : Nat) (g : Ref) (ps : List Ref) (a b c d : Nat) (ns : List Nat) : Array Cell :=
  (#[Cell.n cls, Cell.r g] ++ ((ps ++ List.replicate (7 - ps.length) Ref.zero).map Cell.r).toArray ++
    #[Cell.n a, Cell.n b, Cell.n c, Cell.n d] ++ ((ns ++ List.replicate (4 - ns.length) 0).map Cell.n).toArray)

def push (k : Kind) (cs : Array Cell) : M Ref := do
  let i ← kindIdx k
  if let some r := (← get).rowMemo[(i, cs)]? then return r
  modifyGet fun s => (.priv s.priv.size,
    { s with priv := s.priv.push (cs, i), rowMemo := s.rowMemo.insert (i, cs) (.priv s.priv.size) })

def fact (cls : Nat) (k : Kind) (g : Ref) (ps : List Ref) (a b c : Nat) : M Ref := do
  if let some r := (← get).factMemo[(cls, g, a, b, c)]? then return r
  let r ← push k (cells cls g ps a b c 0 [])
  modify fun s => { s with factMemo := s.factMemo.insert (cls, g, a, b, c) r }
  return r

/-- The row of `e : A`. -/
def tyFact (k : Kind) (g : Ref) (ps : List Ref) (e A : Nat) : M TyR :=
  return ⟨← fact 1 k g ps e A 0, e, A⟩

/-- The row of `a ≡ b : A`. -/
def eqFact (k : Kind) (g : Ref) (ps : List Ref) (a b A : Nat) : M EqR :=
  return ⟨← fact 0 k g ps a b A, a, b, A⟩

/-- The public row of a fact with its handles `a` and `b`, created when the public facts are
fixed. -/
def pubRow (spec : PubSpec) (env : Env) : M (Ref × Nat × Nat) := do
  if let some r := (← get).pubMap[spec]? then return r
  if (← get).sealed then throw s!"public fact not collected: {repr spec}"
  modify fun s => { s with wanted := s.wanted.push spec }
  let (cls, a, b, c, ns) ← match spec with
    | .axTy c us => do
      let some ci := env.find? c | throw "unknown constant"
      let a ← exprRow (.const c us); let b ← exprRow (ci.type.instLevels ci.lparams us)
      pure (8, a, b, 0, [])
    | .axConv c us => do
      let some (lps, v) := env.defnVal? c | throw "not a definition"
      let a ← exprRow (.const c us); let b ← exprRow (v.instLevels lps us)
      pure (7, a, b, 0, [])
    | .schema r us k cus => do
      let some (lps, ri) := env.recInfo? r | throw "not a recursor"
      let some rule := ri.rules.find? (fun rr => rr.ctor == k) | throw "no rule"
      let a ← exprRow (.const r us); let b ← exprRow (rule.rhs.instLevels lps us)
      let c ← exprRow (.const k cus)
      pure (6, a, b, c, [ri.nparams + ri.nmotives + ri.nminors + ri.nindices, ri.nparams + rule.nfields,
        ri.nparams + ri.nmotives + ri.nminors, ri.nparams])
  modifyGet fun s =>
    let r := (Ref.pub s.pubRows.size, a, b)
    (r, { s with pubRows := s.pubRows.push (cells cls .zero [] a b c 0 ns), pubMap := s.pubMap.insert spec r })

/-! ## Contexts -/

/-- A declaration of the context with the row of the context it ends. -/
structure CDecl where
  row : Ref
  x : Nat
  ty : Nat
  val : Option Nat
  deriving Inhabited

/-- Newest declaration first. -/
structure Ctx where
  row : Ref
  decls : List CDecl

def ctxNil : M Ctx := return ⟨← push kCtxNil (cells 2 .zero [] 0 0 0 0 [0, 0, 0]), []⟩

def Ctx.extend (Γ : Ctx) (x ty : Nat) (val : Option Nat) : M Ctx := do
  let r ← match val with
    | none => push (kCtxDecl 1) (cells 2 .zero [Γ.row] ty 0 0 0 [x, x + 1, 1])
    | some v => push (kCtxDecl 2) (cells 2 .zero [Γ.row] ty v 0 0 [x, x + 1, 2])
  return ⟨r, ⟨r, x, ty, val⟩ :: Γ.decls⟩

/-- The rows of a context. -/
def ctxRow : LCtx → M Ctx
  | [] => ctxNil
  | .cdecl x A :: Γ => do (← ctxRow Γ).extend x (← exprRow A) none
  | .ldecl x A v :: Γ => do (← ctxRow Γ).extend x (← exprRow A) (some (← exprRow v))

/-- The membership row of `x`, and its declaration. -/
def memRow (x : Nat) : List CDecl → M (Ref × CDecl)
  | [] => throw s!"free variable {x} not in context"
  | d :: Γ => do
    if d.x = x then return (← push kMemHere (cells 3 d.row [d.row] 0 0 0 0 [x]), d)
    let (sub, dd) ← memRow x Γ
    return (← push kMemThere (cells 3 d.row [dd.row, sub] 0 0 0 0 [x]), dd)

/-! ## Substitution -/

/-- The operation row `opApply tag k v cut e = result`, with the result. -/
partial def opRow (tag k hv cut he : Nat) : M (Ref × Nat) := do
  if let some r := (← get).opMemo[(tag, k, hv, cut, he)]? then return r
  let row := (← get).E.getD he #[]
  let fld := fun (j : Nat) => row.getD j 0
  let put := fun (kind : Kind) (ps : List Ref) (res : Nat) => do
    return (← push kind (cells 4 .zero ps he res hv 0 [tag, k, cut]), res)
  let sub := opRow tag k hv
  let r ← if tag ≤ 1 ∧ fld 8 ≤ cut then put kOpKeep [] he
    else if tag = 2 ∧ fld 9 ≤ k then put kOpAbsKeep [] he else match fld 0 with
    | 0 =>
      let i := fld 1
      if tag = 0 then
        if i < cut then put kInstBvarLt [] he
        else if i = cut then do
          let (r, res) ← opRow 1 cut (← mkBvar 0) 0 hv
          put kInstBvarEq [r] res
        else do put kInstBvarGt [] (← mkBvar (i - 1))
      else if tag = 1 then
        if i < cut then put kLiftBvarLt [] he else do put kLiftBvarGe [] (← mkBvar (i + k))
      else put kOpBvarAbs [] he
    | 1 =>
      let y := fld 1
      if tag ≤ 1 then put kOpFvarKeep [] he
      else if y = k then do put kAbsFvarEq [] (← mkBvar cut)
      else if y < k then put kAbsFvarLt [] he
      else put kAbsFvarGt [] he
    | 4 => do
      let (r1, f) ← sub cut (fld 2); let (r2, a) ← sub cut (fld 3)
      put kOpApp [r1, r2] (← mkApp f a)
    | 7 => do
      let (r1, A) ← sub cut (fld 2); let (r2, v) ← sub cut (fld 3); let (r3, b) ← sub (cut + 1) (fld 4)
      put kOpLet [r1, r2, r3] (← mkLet A v b)
    | 9 => do
      let (r1, x) ← sub cut (fld 2)
      put kOpProj [r1] (← mkProj (fld 1) (fld 5) x)
    | t =>
      if t = 5 ∨ t = 6 then do
        let (r1, A) ← sub cut (fld 2); let (r2, b) ← sub (cut + 1) (fld 3)
        put (kOpBinder t) [r1, r2] (← mkBind t A b)
      else put (kOpLeaf t) [] he
  modify fun s => { s with opMemo := s.opMemo.insert (tag, k, hv, cut, he) r }
  return r

def absRow (x e : Nat) : M (Ref × Nat) := do opRow 2 x (← mkBvar 0) 0 e
def instRow (v e : Nat) : M (Ref × Nat) := opRow 0 0 v 0 e

/-- Head and arguments of an application entry. -/
partial def spine (h : Nat) (args : List Nat := []) : M (Nat × List Nat) := do
  if (← eField h 0) = 4 then spine (← eField h 2) ((← eField h 3) :: args) else return (h, args)

/-! ## The walk -/

mutual
/-- The row of node `c` of `G`, an equation, in `Γ`. -/
partial def convRow (env : Env) (G : CertGraph) (Γ : Ctx) (c : Nat) : M EqR := do
  if let some r := (← get).eqDone[(c, Γ.row)]? then return r
  let some (.inr n) := G.nodes[c]? | throw "certificate node is not an equation"
  let r ← convStep env G Γ n
  modify fun s => { s with eqDone := s.eqDone.insert (c, Γ.row) r }
  return r

/-- The row of node `c` of `G`, a typing, in `Γ`. -/
partial def tyRow (env : Env) (G : CertGraph) (Γ : Ctx) (c : Nat) : M TyR := do
  if let some r := (← get).tyDone[(c, Γ.row)]? then return r
  let some (.inl n) := G.nodes[c]? | throw "certificate node is not a typing"
  let r ← tyStep env G Γ n
  modify fun s => { s with tyDone := s.tyDone.insert (c, Γ.row) r }
  return r

partial def convStep (env : Env) (G : CertGraph) (Γ : Ctx) (c : ConvNode Nat Nat) : M EqR := do
  let g := Γ.row
  match c with
  | .refl c => do
    let j ← tyRow env G Γ c
    eqFact kRefl g [j.row] j.e j.e j.A
  | .symm c => do
    let q ← convRow env G Γ c
    eqFact kSymm g [q.row] q.b q.a q.A
  | .trans c₁ c₂ => do
    let p ← convRow env G Γ c₁
    let q ← convRow env G Γ c₂
    same p.b q.a "trans: the middle terms"
    same p.A q.A "trans: the types"
    if p.a = p.b then return q
    if q.a = q.b then return p
    eqFact kTrans g [p.row, q.row] p.a q.b p.A
  | .convType c cA => do
    let p ← convRow env G Γ c
    let q ← convRow env G Γ cA
    let _ ← sortOf q.A "convType"
    same q.a p.A "convType: the types"
    if q.a = q.b then return p
    eqFact kConvType g [p.row, q.row] p.a p.b q.b
  | .beta cf ca => do
    let f ← tyRow env G Γ cf
    let x ← tyRow env G Γ ca
    let (D, body, _) ← node 5 f.e "beta"
    let (D', B, _) ← node 6 f.A "beta"
    same D D' "beta: the domains"
    same x.A D "beta: the argument's type and the domain"
    let (r1, res) ← instRow x.e body
    let (r2, A) ← instRow x.e B
    eqFact kBeta g [r1, f.row, x.row, r2] (← mkApp f.e x.e) res A
  | .delta c => do
    let j ← tyRow env G Γ c
    let _ ← node 3 j.e "delta"
    let n ← eField j.e 5
    let lv := (← get).lv
    let us := ([← eField j.e 6, ← eField j.e 7].take n).map (fun l => lv.getD l .zero)
    let (p, a, v) ← pubRow (.axConv (← eField j.e 1) us) env
    same a j.e "delta: the constants"
    eqFact kAxConv g [p, j.row] j.e v j.A
  | .zetaLet c => do
    let j ← tyRow env G Γ c
    let (_, v, body) ← node 7 j.e "zetaLet"
    let (r, res) ← instRow v body
    eqFact kZetaLet g [r, j.row] j.e res j.A
  | .zetaFVar x => do
    let (m, d) ← memRow x Γ.decls
    match d.val with
    | some v => eqFact kZetaFVar g [m, d.row] (← mkFvar x) v d.ty
    | none => throw "zeta of a non-let variable"
  | .iota rn us pre k cus _ extra c => do
    unless extra.isEmpty do throw "iota under an application: the step is stated without its extra arguments"
    let j ← tyRow env G Γ c
    let some (_, ri) := env.recInfo? rn | throw "not a recursor"
    let (σ, rH, rhs) ← pubRow (.schema rn us k cus) env
    let kH ← exprRow (.const k cus)
    let (L₀, K₀, _) ← node 4 j.e "iota"
    let (hr, pre') ← spine L₀
    let (hk, cargs) ← spine K₀
    same hr rH "iota: the recursors"
    same hk kH "iota: the constructors"
    same pre'.length pre.length "iota: the numbers of arguments"
    let np := pre'.length
    let m := ri.nparams + ri.nmotives + ri.nminors
    let dp := ri.nparams
    let mut w ← push kIStart (cells 5 .zero [σ] rH rhs kH 0 [0])
    let mut L := rH
    let mut R := rhs
    let mut K := kH
    let mut i := 0
    for v in pre' do
      L ← mkApp L v
      if i < m then
        R ← mkApp R v
        w ← push kIPreSel (cells 5 .zero [σ, w] L R K v [i + 1])
      else
        w ← push kIPreUnsel (cells 5 .zero [σ, w] L R K v [i + 1])
      i := i + 1
    i := 0
    for v in cargs do
      K ← mkApp K v
      if i < dp then
        w ← push kICargDrop (cells 5 .zero [σ, w] L R K v [np + i + 1, np + dp])
      else
        R ← mkApp R v
        w ← push kICargSel (cells 5 .zero [σ, w] L R K v [np + i + 1, np + dp])
      i := i + 1
    eqFact kIota g [w, σ, j.row] j.e R j.A
  | .sortEq v c => do
    let j ← tyRow env G Γ c
    let l ← sortOf j.e "sortEq"
    let l' ← lvlRow v
    same (← lvlVal l) (← lvlVal l') "sortEq: the levels"
    eqFact kSortEq g [j.row] j.e (← mkSort l') j.A
  | .congApp c₁ c₂ => do
    let p ← convRow env G Γ c₁
    let q ← convRow env G Γ c₂
    let (D, B, _) ← node 6 p.A "congApp"
    same q.A D "congApp: the argument's type and the domain"
    let (r, A) ← instRow q.a B
    eqFact kCongApp g [p.row, q.row, r] (← mkApp p.a q.a) (← mkApp p.b q.b) A
  | .congLam x c₁ c₂ => do
    let (p, Γ', q, o1, o2, b, b') ← convBinder env G Γ x c₁ c₂
    let (o3, B) ← absRow x q.A
    eqFact kCongLam g [p.row, Γ'.row, q.row, o1, o2, o3] (← mkBind 5 p.a b) (← mkBind 5 p.b b') (← mkBind 6 p.a B)
  | .congForall x c₁ c₂ => do
    let (p, Γ', q, o1, o2, b, b') ← convBinder env G Γ x c₁ c₂
    let u ← sortOf p.A "congForall"
    let v ← sortOf q.A "congForall"
    eqFact kCongPi g [p.row, Γ'.row, q.row, o1, o2] (← mkBind 6 p.a b) (← mkBind 6 p.b b')
      (← mkSort (← mkL 3 u v))
  | .projStruct .. | .natLitSucc .. | .natLitZero .. | .constLevels .. | .congProj .. | .etaLam ..
  | .proofIrrel .. =>
    throw "conversion step without a flat kind (projections, nat literals, constLevels, etaLam, proofIrrel)"

/-- What `λ` and `Π` congruence share. -/
partial def convBinder (env : Env) (G : CertGraph) (Γ : Ctx) (x c₁ c₂ : Nat) :
    M (EqR × Ctx × EqR × Ref × Ref × Nat × Nat) := do
  let p ← convRow env G Γ c₁
  let _ ← sortOf p.A "binder congruence"
  let Γ' ← Γ.extend x p.a none
  let q ← convRow env G Γ' c₂
  let (o1, b) ← absRow x q.a
  let (o2, b') ← absRow x q.b
  return (p, Γ', q, o1, o2, b, b')

partial def tyStep (env : Env) (G : CertGraph) (Γ : Ctx) (c : TyNode Nat Nat) : M TyR := do
  let g := Γ.row
  match c with
  | .fvar x => do
    let (m, d) ← memRow x Γ.decls
    tyFact kTyFvar g [m, d.row] (← mkFvar x) d.ty
  | .sort u => do
    let l ← lvlRow u
    tyFact kTySort g [] (← mkSort l) (← mkSort (← mkL 1 l 0))
  | .const n us => do
    let (p, a, ty) ← pubRow (.axTy n us) env
    tyFact kTyAx g [p] a ty
  | .app cf ca => do
    let f ← tyRow env G Γ cf
    let x ← tyRow env G Γ ca
    let (D, B, _) ← node 6 f.A "app"
    same x.A D "app: the argument's type and the domain"
    let (r, A) ← instRow x.e B
    tyFact kTyApp g [f.row, x.row, r] (← mkApp f.e x.e) A
  | .lam x cA cb => do
    let A ← tyRow env G Γ cA
    let _ ← sortOf A.A "lam"
    let Γ' ← Γ.extend x A.e none
    let b ← tyRow env G Γ' cb
    let (o1, b') ← absRow x b.e
    let (o2, B') ← absRow x b.A
    tyFact kTyLam g [A.row, Γ'.row, b.row, o1, o2] (← mkBind 5 A.e b') (← mkBind 6 A.e B')
  | .forallE x cA cB => do
    let A ← tyRow env G Γ cA
    let u ← sortOf A.A "forallE"
    let Γ' ← Γ.extend x A.e none
    let B ← tyRow env G Γ' cB
    let v ← sortOf B.A "forallE"
    let (o1, B') ← absRow x B.e
    tyFact kTyPi g [A.row, Γ'.row, B.row, o1] (← mkBind 6 A.e B') (← mkSort (← mkL 3 u v))
  | .letE x cA cv cb => do
    let A ← tyRow env G Γ cA
    let _ ← sortOf A.A "letE"
    let v ← tyRow env G Γ cv
    same v.A A.e "letE: the value's type and the declared type"
    let Γ' ← Γ.extend x A.e (some v.e)
    let b ← tyRow env G Γ' cb
    let (o1, b') ← absRow x b.e
    let (o2, B') ← absRow x b.A
    let (o3, res) ← instRow v.e B'
    tyFact kTyLet g [A.row, v.row, Γ'.row, b.row, o1, o2, o3] (← mkLet A.e v.e b') res
  | .conv c cc => do
    let j ← tyRow env G Γ c
    let q ← convRow env G Γ cc
    let _ ← sortOf q.A "conv"
    same q.a j.A "conv: the types"
    if q.a = q.b then return j
    tyFact kTyConv g [j.row, q.row] j.e q.b
  | .ofDefEq c => do
    let q ← convRow env G Γ c
    tyFact kTyOfConv g [q.row] q.b q.A
  | .lit _ | .proj .. => throw "typing step without a flat kind (literals, projections)"
end

/-! ## Assembling the tables -/

structure Flat where
  shape : ZkLeanShape
  L : Array (Array Nat)
  E : Array (Array Nat)
  F : Array (Array Nat)
  /-- Kind index of each level, expression and private fact entry (`none` for public rows). -/
  kL : Array Nat
  kE : Array Nat
  kF : Array (Option Nat)
  pubIo : Array Nat
  /-- With a fixed interface: the level and expression entries of the interface's facts, which
  precede the goal's own entries (`0, 0` otherwise). -/
  ifaceL : Nat := 0
  ifaceE : Nat := 0
  /-- Public and private facts plus the goal, excluding only padding. -/
  liveFacts : Nat

def ceilLog2 (n : Nat) : Nat := Id.run do
  let mut b := 0
  while 2 ^ b < n do b := b + 1
  return b

def lvlKind (row : Array Nat) (L : Array (Array Nat)) : Nat :=
  let va := (L.getD (row.getD 1 0) #[]).getD 3 0
  let vb := (L.getD (row.getD 2 0) #[]).getD 3 0
  match row.getD 0 0 with
  | 0 => 0
  | 1 => 1
  | 2 => if vb ≤ va then 2 else 3
  | _ => if vb = 0 then 4 else if vb ≤ va then 5 else 6

def exprKind (row : Array Nat) : Nat :=
  match row.getD 0 0 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 8 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8 | _ => 9

/-! ### Evaluating the row programs -/

/-- Entry `me` of a table satisfies the common atoms and kind `kind` of `P` over the tables
`tabs`. The free words are those the kind's own equations and sums determine, in order. -/
def replayRow (P : Prog) (reads : Array ReadSlot) (tabs : Array (Array (Array Nat))) (kind : List Atom)
    (me : Nat) (row : Array Nat) : Bool := Id.run do
  let mut ra : Array Nat := Array.replicate P.nra 0
  let val0 := fun (ra : Array Nat) (s : Sym) => match s with
    | .f j => row[j]?
    | .ra k => ra[k]?
    | .c n => some n
    | .me => some me
    | .rd _ _ => none
  let val := fun (ra : Array Nat) (s : Sym) => match s with
    | .rd k j => do
      let slot ← reads[k]?
      let t ← tabs[slot.table]?
      let r ← t[← val0 ra slot.addr]?
      r[j]?
    | s => val0 ra s
  for a in kind do
    match a with
    | .eq (.ra j) s => if let some v := val ra s then ra := ra.set! j v
    | .add x y (.ra j) => if let (some u, some v) := (val ra x, val ra y) then ra := ra.set! j (u + v)
    | _ => pure ()
  let test := fun (a : Atom) => match a with
    | .eq x y => match val ra x, val ra y with | some u, some v => u == v | _, _ => false
    | .le x y => match val ra x, val ra y with | some u, some v => u ≤ v | _, _ => false
    | .lt x y => match val ra x, val ra y with | some u, some v => u < v | _, _ => false
    | .add x y z => match val ra x, val ra y, val ra z with | some u, some v, some w => u + v == w | _, _, _ => false
  let inRange := reads.all fun s => match val0 ra s.addr, tabs[s.table]? with
    | some h, some t => h < t.size
    | _, _ => false
  return inRange && P.common.all test && kind.all test

/-- The first entry whose row program is not satisfied, with its table. The public fact rows are
not among them: `statementOk` checks those. -/
def Flat.replay (f : Flat) : Option (String × Nat) := Id.run do
  let tabs := #[f.L, f.E, f.F]
  let run := fun (P : Prog) => replayRow P P.reads.toArray tabs
  let kinds := fun (P : Prog) => P.kinds.toArray
  let (kl, ke, kf, kg) := (kinds lvlProg, kinds exprProg, kinds factProg, kinds goalProg)
  let (rl, re, rf, rg) := (run lvlProg, run exprProg, run factProg, run goalProg)
  let bad := fun (kind : Option (List Atom)) (go : List Atom → Bool) => !(kind.elim false go)
  for h in [0:f.L.size] do
    if bad (kl[f.kL[h]!]?) (rl · h f.L[h]!) then return some ("level", h)
  for h in [0:f.E.size] do
    if bad (ke[f.kE[h]!]?) (re · h f.E[h]!) then return some ("expression", h)
  for r in [f.shape.pubF:f.F.size - 1] do
    if bad (f.kF[r]!.bind (kf[·]?)) (rf · r f.F[r]!) then return some ("fact", r)
  let r := f.F.size - 1
  if bad (f.kF[r]!.bind (kg[·]?)) (rg · r f.F[r]!) then return some ("goal", r)
  return none

/-- Expression entries a private or public fact row names. -/
def rowExprs (cs : Array Cell) : List Nat :=
  [9, 10, 11, 12].filterMap fun j => match cs[j]? with
    | some (Cell.n v) => some v
    | _ => none

/-- Expression children of an entry. -/
def exprKids (row : Array Nat) : List Nat :=
  match row.getD 0 0 with
  | 4 | 5 | 6 => [row.getD 2 0, row.getD 3 0]
  | 7 => [row.getD 2 0, row.getD 3 0, row.getD 4 0]
  | 9 => [row.getD 2 0]
  | _ => []

/-- New indices for the kept entries of a table, in order. -/
def renumber (keep : Array Bool) : Array Nat := Id.run do
  let mut out := Array.mkEmpty keep.size
  let mut n := 0
  for b in keep do
    out := out.push n
    if b then n := n + 1
  return out

def kept {α : Type} (keep : Array Bool) (xs : Array α) : Array α :=
  (xs.zip keep).filterMap fun (x, b) => if b then some x else none

/-- Drop the private rows the kept references do not reach, and the private expression and level
entries no kept row needs. The public prefixes stay as they are. Returns the new handle of `pf`. -/
def prune (st : St) (pubL pubE : Nat) (roots : List Ref) (pf : Nat) : St × (Ref → Ref) × Nat := Id.run do
  let mut kF := Array.replicate st.priv.size false
  for r in roots do if let .priv i := r then kF := kF.set! i true
  for i' in [0:st.priv.size] do
    let i := st.priv.size - 1 - i'
    if kF[i]! then
      for c in st.priv[i]!.1 do if let .r (.priv p) := c then kF := kF.set! p true
  let mut kE := (Array.range st.E.size).map (decide <| · < pubE)
  kE := kE.set! pf true
  for i in [0:st.priv.size] do
    if kF[i]! then for h in rowExprs st.priv[i]!.1 do kE := kE.set! h true
  for i' in [0:st.E.size] do
    let i := st.E.size - 1 - i'
    if kE[i]! then for h in exprKids st.E[i]! do kE := kE.set! h true
  let mut kL := (Array.range st.L.size).map (decide <| · < pubL)
  for i in [0:st.E.size] do
    let row := st.E[i]!
    if kE[i]! then
      if row[0]! = 2 ∨ row[0]! = 3 then kL := (kL.set! row[6]! true).set! row[7]! true
  for i' in [0:st.L.size] do
    let i := st.L.size - 1 - i'
    if kL[i]! then kL := (kL.set! st.L[i]![1]! true).set! st.L[i]![2]! true
  let (nF, nE, nL) := (renumber kF, renumber kE, renumber kL)
  let ref := fun (r : Ref) => match r with | .priv i => .priv nF[i]! | r => r
  let cell := fun (j : Nat) (c : Cell) => match c with
    | .r x => .r (ref x)
    | .n v => if 9 ≤ j ∧ j ≤ 12 then .n nE[v]! else .n v
  let lvl := fun (row : Array Nat) => (row.set! 1 nL[row[1]!]!).set! 2 nL[row[2]!]!
  let expr := fun (row : Array Nat) => match row[0]! with
    | 2 | 3 => (row.set! 6 nL[row[6]!]!).set! 7 nL[row[7]!]!
    | 4 | 5 | 6 => (row.set! 2 nE[row[2]!]!).set! 3 nE[row[3]!]!
    | 7 => ((row.set! 2 nE[row[2]!]!).set! 3 nE[row[3]!]!).set! 4 nE[row[4]!]!
    | 9 => row.set! 2 nE[row[2]!]!
    | _ => row
  let st' := { st with
    L := (kept kL st.L).map lvl
    E := (kept kE st.E).map expr
    priv := (kept kF st.priv).map fun (cs, k) => (cs.mapIdx cell, k) }
  return (st', ref, nE[pf]!)

def resolve (npub : Nat) : Cell → Nat
  | .n v => v
  | .r (.pub i) => i
  | .r (.priv i) => npub + i
  | .r .zero => 0

/-- Flatten `cert : pf : goal` (closed, in `env`). The public fact rows are the facts the
certificate uses, in the order it first uses them; or, when `pubSpecs` is not empty, exactly
`pubSpecs` in that order (a fixed interface: the public prefix then does not depend on the proof,
and a certificate using a fact outside it is refused). `Flat.replayed` evaluates the row programs on them. -/
def flattenRows (env : Env) (goal : Expr) (cert : CertGraph) (minBitsF : Nat := 0)
    (pubSpecs : Array PubSpec := #[]) : Except String Flat := do
  let walk : M (Ctx × TyR) := do
    let nil ← ctxNil
    return (nil, ← tyRow env cert nil cert.root)
  -- the public facts are collected by a first walk, unless the caller fixed them
  let wanted ← if pubSpecs.isEmpty then do
    let (_, st) ← walk.run {}
    pure st.wanted
  else pure pubSpecs
  -- public prefixes first; a fixed interface's facts before the goal, so the prefix of
  -- every statement over one interface is the same
  let pre : M (Nat × Nat × Nat) := do
    let _ ← lvlRow .zero
    if pubSpecs.isEmpty then
      let g ← exprRow goal
      for spec in wanted do let _ ← pubRow spec env
      modify fun s => { s with sealed := true }
      return (0, 0, g)
    for spec in pubSpecs do let _ ← pubRow spec env
    let s ← get
    let g ← exprRow goal
    modify fun s => { s with sealed := true }
    return (s.L.size, s.E.size, g)
  let ((ifaceL, ifaceE, goalH), st) ← pre.run {}
  let pubL := st.L.size; let pubE := st.E.size; let pubF := st.pubRows.size
  let ((nil, top), st) ← walk.run st
  unless top.A = goalH do throw "certificate does not conclude the goal"
  let (st, ref, pf) := prune st pubL pubE [nil.row, top.row] top.e
  let nPriv := st.priv.size
  let nF := pubF + nPriv + 1
  let bitsF := max minBitsF (ceilLog2 nF)
  let capF := 2 ^ bitsF
  let bitsL := max 1 (ceilLog2 st.L.size)
  let bitsE := max 1 (ceilLog2 (st.E.size + 1))
  let capL := 2 ^ bitsL; let capE := 2 ^ bitsE
  let sh : ZkLeanShape := ⟨bitsL, bitsE, bitsF, pubL, pubE, pubF⟩
  let res := resolve pubF
  let L := st.L ++ Array.replicate (capL - st.L.size) #[0, 0, 0, 0]
  let E := st.E ++ Array.replicate (capE - st.E.size) #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  let pubRows := st.pubRows.map (·.map res)
  let privRows := st.priv.map (fun (cs, _) => cs.map res)
  let pad := cells 2 .zero [] 0 0 0 0 [0, 0, 0]
  let padIdx ← (kindIdx kCtxNil).run' {}
  let goalRow := cells 9 (ref nil.row) [ref top.row] pf goalH 0 0 []
  let F := pubRows ++ privRows ++ Array.replicate (capF - nF) (pad.map res) ++ #[goalRow.map res]
  let kF := Array.replicate pubF none ++ st.priv.map (fun p => some p.2) ++
    Array.replicate (capF - nF) (some padIdx) ++ #[some 0]
  let pubIo := (L.extract 0 pubL).flatten ++ (E.extract 0 pubE).flatten ++ (F.extract 0 pubF).flatten ++ #[goalH]
  return ⟨sh, L, E, F, L.map (lvlKind · L), E.map exprKind, kF, pubIo, ifaceL, ifaceE, nF⟩

/-- The tables, when every entry satisfies its row program. -/
def Flat.replayed (f : Flat) : Except String Flat :=
  match f.replay with
  | some (t, i) => throw s!"{t} entry {i} does not satisfy its row program"
  | none => return f

/-- `flattenRows`, with every row checked. -/
def flatten (env : Env) (goal : Expr) (cert : CertGraph) (minBitsF : Nat := 0)
    (pubSpecs : Array PubSpec := #[]) : Except String Flat := do
  (← flattenRows env goal cert minBitsF pubSpecs).replayed

/-! ### Closed typings worth sharing -/

/-- The level and the expression at a handle. -/
partial def Flat.level (f : Flat) (h : Nat) : Level :=
  let r := f.L[h]!
  match r[0]! with
  | 1 => .succ (f.level r[1]!)
  | 2 => .max (f.level r[1]!) (f.level r[2]!)
  | 3 => .imax (f.level r[1]!) (f.level r[2]!)
  | _ => .zero

partial def Flat.expr (f : Flat) (h : Nat) : Expr :=
  let r := f.E[h]!
  match r[0]! with
  | 1 => .fvar r[1]!
  | 2 => .sort (f.level r[6]!)
  | 3 => .const r[1]! (([r[6]!, r[7]!].take r[5]!).map f.level)
  | 4 => .app (f.expr r[2]!) (f.expr r[3]!)
  | 5 => .lam (f.expr r[2]!) (f.expr r[3]!)
  | 6 => .forallE (f.expr r[2]!) (f.expr r[3]!)
  | 7 => .letE (f.expr r[2]!) (f.expr r[3]!) (f.expr r[4]!)
  | 8 => .lit (.natVal r[1]!)
  | 9 => .proj r[1]! r[5]! (f.expr r[2]!)
  | _ => .bvar r[1]!

/-- Meet two visited rows by advancing the deeper one to its parent (on a tie, the
first). Only the root has depth zero. Each advance decreases the sum of depths,
initially at most twice the root index, with the root the last possible meeting. -/
private def climb (parent depth : Array Nat) (root : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => root
  | fuel + 1, a, b =>
    if a = b then a
    else if a = root ∨ depth[a]! < depth[b]! then climb parent depth root fuel a parent[b]!
    else climb parent depth root fuel parent[a]! b

private def meetRows (parent depth : Array Nat) (root a b : Nat) : Nat :=
  climb parent depth root (root + root) a b

-- In particular all unused reference slots point at row zero, usually dominated
-- directly by the goal. Walking all the way up from each such use costs quadratic time.
private def meetRowsFast (parent depth : Array Nat) (root a b : Nat) : Nat :=
  if a = root then root else climb parent depth root (root + root) a b

@[csimp] private theorem meetRows_eq : meetRows = meetRowsFast := by
  funext parent depth root a b
  unfold meetRows meetRowsFast
  split
  · subst a
    generalize root + root = fuel
    induction fuel generalizing b with
    | zero => rfl
    | succ fuel ih => simp [climb, ih]
  · rfl

/-- The closed typings `e : A` with rows in several contexts, and how many rows one row of each
would save, largest first. The rows a row is responsible for are those it dominates: every
path from the goal to them passes through it. -/
def Flat.repeats (f : Flat) : Array (Nat × PanZk.ZkLean.Prover.PKey) := Id.run do
  let n := f.F.size
  let mut idom : Array Nat := Array.replicate n n
  let mut depth : Array Nat := Array.replicate n 0
  for i' in [0:n] do
    let i := n - 1 - i'
    if i' ≠ 0 then
      if idom[i]! = n then continue
      depth := depth.set! i (depth[idom[i]!]! + 1)
    if f.kF[i]!.isNone then continue
    for j in [1:9] do
      let p := f.F[i]![j]!
      if p < i then
        let a := idom[p]!
        let next := if a = n then i else meetRows idom depth (n - 1) a i
        idom := idom.set! p next
  let mut size : Array Nat := Array.replicate n 1
  let mut found : Std.HashMap (Nat × Nat) (Nat × Nat × Nat) := {}
  for i in [0:n-1] do
    if idom[i]! = n then continue
    let r := f.F[i]!
    let sz := size[i]!
    size := size.modify idom[i]! (· + sz)
    if f.kF[i]!.isSome ∧ r[0]! = 1 ∧ f.E[r[9]!]![9]! = 0 ∧ f.E[r[10]!]![9]! = 0 then
      let (c, t, m) := found.getD (r[9]!, r[10]!) (0, 0, 0)
      found := found.insert (r[9]!, r[10]!) (c + 1, t + sz, max m sz)
  -- a use of the `let` costs a lookup, an unfolding and the typing read off it
  let gains := found.toArray.filterMap fun (k, c, t, m) =>
    if t > m + 3 * c then some (t - m - 3 * c, k) else none
  return (gains.qsort fun a b => a.1 > b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))).map
    fun (g, e, A) => (g, ⟨f.expr e, f.expr A⟩)

/-- The tables of the closed statement `goal`, proved by `proof` under `let`s of the closed typings
that `Flat.repeats` finds worth sharing: up to `step` more in each round, while the rows go down.
Returns the fewest rows seen, which are the ones it checks. -/
def proveFlat (env : Env) (fuel : Nat) (goal proof : Expr) (pubSpecs : Array PubSpec := #[])
    (base : Nat := 2 ^ 20) (step : Nat := 8) (rounds : Nat := 8) : Except String Flat := do
  let mut shared : List PanZk.ZkLean.Prover.PKey := []
  let mut best : Option Flat := none
  for round in [0:rounds] do
    let some cert := PanZk.ZkLean.Prover.proveShared env fuel proof goal shared base
      | throw "no certificate that the proof has the goal's type"
    let f ← flattenRows env goal cert 0 pubSpecs
    if best.any (·.liveFacts + 50 ≤ f.liveFacts) then break
    if best.all (f.liveFacts < ·.liveFacts) then best := some f
    if round + 1 = rounds then break  -- only the next certificate consumes these gains
    let more := f.repeats.toList.filter fun (gain, t) => gain ≥ 100 && !shared.contains t
    if more.isEmpty then break
    shared := shared ++ (more.take step).map (·.2)
  match best with
  | some f => f.replayed
  | none => throw "no rounds"

def Flat.pubWords (f : Flat) : List (BitVec 64) := f.pubIo.toList.map (BitVec.ofNat 64)

/-! ## Text emission -/

def symTxt : Sym → String
  | .f j => s!"f {j}"
  | .rd k j => s!"rd {k} {j}"
  | .ra k => s!"ra {k}"
  | .c n => s!"c {n}"
  | .me => "me"

def atomTxt : Atom → String
  | .eq a b => s!"eq {symTxt a} {symTxt b}"
  | .le a b => s!"le {symTxt a} {symTxt b}"
  | .lt a b => s!"lt {symTxt a} {symTxt b}"
  | .add a b c => s!"add {symTxt a} {symTxt b} {symTxt c}"

def progTxt (name : String) (P : Prog) : String :=
  let reads := P.reads.map (fun s => s!"read {s.table} {symTxt s.addr}\n")
  let common := P.common.map (fun a => s!"atom {atomTxt a}\n")
  let kinds := P.kinds.map (fun k => s!"kind {k.length}\n" ++ String.join (k.map (fun a => s!"atom {atomTxt a}\n")))
  s!"prog {name} {P.reads.length} {P.nra} {P.common.length} {P.kinds.length}\n" ++ String.join reads ++
    String.join common ++ String.join kinds

/-- `ZLPROG` v2: the shape, the word layout and the four row programs (`SlabDsl` gadgets: three
words per slot, one carry word per common comparison or sum). -/
def zlprog (sh : ZkLeanShape) : String :=
  s!"ZLPROG 2\nshape {sh.bitsL} {sh.bitsE} {sh.bitsF} {sh.pubL} {sh.pubE} {sh.pubF}\n" ++
  s!"layout {sh.offE} {sh.offF} {sh.auxL} {sh.auxE} {sh.auxF} {sh.awL} {sh.awE} {sh.awF} {sh.numWords}\n" ++
  progTxt "lvl" lvlProg ++ progTxt "expr" exprProg ++ progTxt "fact" factProg ++ progTxt "goal" goalProg

/-- `ZLFACE` v1: the public prefix a fixed interface puts before any goal over it: the goal's
head constant, the interface's level and expression entries, and the public fact rows. Every
statement `head code` over the interface starts with these words. -/
def zlface (f : Flat) (head : Nat) : String :=
  let L := (f.L.extract 0 f.ifaceL).flatten
  let E := (f.E.extract 0 f.ifaceE).flatten
  let F := (f.F.extract 0 f.shape.pubF).flatten
  let ws := fun (xs : Array Nat) => String.join (xs.toList.map (fun v => s!" {v}"))
  s!"ZLFACE 1\nhead {head}\nL {f.ifaceL}{ws L}\nE {f.ifaceE}{ws E}\nF {f.shape.pubF}{ws F}\n"

def rowTxt (k : String) (row : Array Nat) : String :=
  k ++ String.join (row.toList.map (fun v => s!" {v}")) ++ "\n"

/-- `ZLWIT` v1: the public words and the three tables with each entry's kind. -/
def zlwit (f : Flat) : String :=
  s!"ZLWIT 1\npubio {f.pubIo.size}" ++ String.join (f.pubIo.toList.map (fun v => s!" {v}")) ++ "\n" ++
  s!"L {f.L.size}\n" ++ String.join ((f.L.zip f.kL).toList.map (fun (r, k) => rowTxt (toString k) r)) ++
  s!"E {f.E.size}\n" ++ String.join ((f.E.zip f.kE).toList.map (fun (r, k) => rowTxt (toString k) r)) ++
  s!"F {f.F.size}\n" ++ String.join ((f.F.zip f.kF).toList.map (fun (r, k) =>
    rowTxt (match k with | some k => toString k | none => "p") r))

end PanZk.ZkLean.SlabEmit.Prover
