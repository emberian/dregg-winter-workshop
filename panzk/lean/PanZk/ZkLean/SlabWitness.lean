/-
# PanZk.ZkLean.SlabWitness — untrusted: flatten a certificate into the ZkLean tables

Nothing here is trusted. `flatten env goal cert` walks a `TyCert` (as produced by
`PanZk.ZkLean.Prover`) and writes the three flat tables of `PanZk.ZkLean.Flat`: hash-consed level
and expression arenas, and one fact row per judgement, substitution / lifting / abstraction step,
context node, context lookup and iota-walk step, each tagged with the kind it satisfies. Public
rows (constant types, definition unfoldings, recursor rules) and the expressions they mention are
placed in the public prefixes.

`ZkLeanSlabEmit` writes the circuit (`SLBC` v2: one `UniformRowBlock` per table), its row
programs (`ZLPROG` v2, the layout a witness filler needs) and the tables of the example statement
(`ZLWIT` v1).
-/
import PanZk.ZkLean.SlabEmit
import PanZk.ZkLean.TypeCheckCert
import Std.Data.HashMap

namespace PanZk.ZkLean.SlabEmit.Prover

open PanZk.ZkLean
open PanZk.ZkLean.Slab
open PanZk.ZkLean.Flat
open Dsig.Compiler.SlabCircuit

deriving instance Hashable for Level
deriving instance Hashable for Lit
deriving instance Hashable for Expr
deriving instance Hashable for LDecl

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

structure St where
  compact : Bool := false
  L : Array (Array Nat) := #[]
  lmap : Std.HashMap Level Nat := {}
  E : Array (Array Nat) := #[]
  emap : Std.HashMap Expr Nat := {}
  pubRows : Array (Array Cell) := #[]
  pubMap : Std.HashMap PubSpec Ref := {}
  priv : Array (Array Cell × Nat) := #[]
  ctxMemo : Std.HashMap LCtx Ref := {}
  opMemo : Std.HashMap (Nat × Nat × Nat × Nat × Nat) (Ref × Expr) := {}
  /-- Private fact rows by kind and cells: a row is a judgement fixed by them, so an identical
  row (and with it an identical sub-derivation) is written once. -/
  rowMemo : Std.HashMap (Nat × Array Cell) Ref := {}
  /-- `false` while collecting the public facts, `true` once they are fixed. -/
  sealed : Bool := false
  wanted : Array PubSpec := #[]
  deriving Inhabited

abbrev M := StateT St (Except String)

def kindIdx (k : List Atom) : M Nat :=
  match factKinds.idxOf? k with
  | some i => pure i
  | none => throw "unknown kind"

partial def lvlRow (l : Level) : M Nat := do
  if let some h := (← get).lmap[l]? then return h
  let row ← match l with
    | .zero => pure #[0, 0, 0, 0]
    | .succ a => do let ha ← lvlRow a; pure #[1, ha, 0, Level.eval (fun _ => 0) l]
    | .max a b => do
      let ha ← lvlRow a; let hb ← lvlRow b; pure #[2, ha, hb, Level.eval (fun _ => 0) l]
    | .imax a b => do
      let ha ← lvlRow a; let hb ← lvlRow b; pure #[3, ha, hb, Level.eval (fun _ => 0) l]
    | .param _ => throw "universe parameter in a closed statement"
  let s ← get
  set { s with L := s.L.push row, lmap := s.lmap.insert l s.L.size }
  return s.L.size

/-- The range fields (`8`: loose bound variable range, `9`: one above the largest free
variable) of entry `h`. -/
def rangeOf (h : Nat) : M (Nat × Nat) := do
  let row := (← get).E.getD h #[]
  return (row.getD 8 0, row.getD 9 0)

partial def exprRow (e : Expr) : M Nat := do
  if let some h := (← get).emap[e]? then return h
  let bin := fun (hA hb : Nat) => do
    let (rA, vA) ← rangeOf hA; let (rb, vb) ← rangeOf hb; pure (max rA (rb - 1), max vA vb)
  let row ← match e with
    | .bvar i => pure #[0, i, 0, 0, 0, 0, 0, 0, i + 1, 0]
    | .fvar x => pure #[1, x, 0, 0, 0, 0, 0, 0, 0, x + 1]
    | .sort u => do let l ← lvlRow u; pure #[2, 0, 0, 0, 0, 0, l, 0, 0, 0]
    | .const c us => do
      match us with
      | [] => pure #[3, c, 0, 0, 0, 0, 0, 0, 0, 0]
      | [u] => do let l ← lvlRow u; pure #[3, c, 0, 0, 0, 1, l, 0, 0, 0]
      | [u, v] => do let l ← lvlRow u; let m ← lvlRow v; pure #[3, c, 0, 0, 0, 2, l, m, 0, 0]
      | _ => throw "constant with more than two universe arguments"
    | .app f a => do
      let hf ← exprRow f; let ha ← exprRow a
      let (rf, vf) ← rangeOf hf; let (ra, va) ← rangeOf ha
      pure #[4, 0, hf, ha, 0, 0, 0, 0, max rf ra, max vf va]
    | .lam A b => do
      let hA ← exprRow A; let hb ← exprRow b; let (r, v) ← bin hA hb
      pure #[5, 0, hA, hb, 0, 0, 0, 0, r, v]
    | .forallE A b => do
      let hA ← exprRow A; let hb ← exprRow b; let (r, v) ← bin hA hb
      pure #[6, 0, hA, hb, 0, 0, 0, 0, r, v]
    | .letE A v b => do
      let hA ← exprRow A; let hv ← exprRow v; let hb ← exprRow b
      let (r1, v1) ← bin hA hb; let (r2, v2) ← rangeOf hv
      pure #[7, 0, hA, hv, hb, 0, 0, 0, max r1 r2, max v1 v2]
    | .lit (.natVal n) => pure #[8, n, 0, 0, 0, 0, 0, 0, 0, 0]
    | .proj s i x => do
      let hx ← exprRow x; let (r, v) ← rangeOf hx
      pure #[9, s, hx, 0, 0, i, 0, 0, r, v]
  let s ← get
  set { s with E := s.E.push row, emap := s.emap.insert e s.E.size }
  return s.E.size

def cells (cls : Nat) (g : Ref) (ps : List Ref) (a b c d : Nat) (ns : List Nat) : Array Cell :=
  (#[Cell.n cls, Cell.r g] ++ ((ps ++ List.replicate (7 - ps.length) Ref.zero).map Cell.r).toArray ++
    #[Cell.n a, Cell.n b, Cell.n c, Cell.n d] ++ ((ns ++ List.replicate (4 - ns.length) 0).map Cell.n).toArray)

def push (k : List Atom) (cs : Array Cell) : M Ref := do
  let i ← kindIdx k
  let s ← get
  if let some r := s.rowMemo[(i, cs)]? then return r
  set { s with priv := s.priv.push (cs, i), rowMemo := s.rowMemo.insert (i, cs) (.priv s.priv.size) }
  return .priv s.priv.size

/-- The public row of a fact, created when the public facts are fixed. -/
def pubRow (spec : PubSpec) (env : Env) : M Ref := do
  if let some r := (← get).pubMap[spec]? then return r
  if (← get).sealed then throw s!"public fact not collected: {repr spec}"
  modify fun s => { s with wanted := s.wanted.push spec }
  let cs ← match spec with
    | .axTy c us => do
      let some ci := env.find? c | throw "unknown constant"
      pure (cells 8 .zero [] (← exprRow (.const c us)) (← exprRow (ci.type.instLevels ci.lparams us)) 0 0 [])
    | .axConv c us => do
      let some (lps, v) := env.defnVal? c | throw "not a definition"
      pure (cells 7 .zero [] (← exprRow (.const c us)) (← exprRow (v.instLevels lps us)) 0 0 [])
    | .schema r us k cus => do
      let some (lps, ri) := env.recInfo? r | throw "not a recursor"
      let some rule := ri.rules.find? (fun rr => rr.ctor == k) | throw "no rule"
      pure (cells 6 .zero [] (← exprRow (.const r us)) (← exprRow (rule.rhs.instLevels lps us))
        (← exprRow (.const k cus)) 0
        [ri.nparams + ri.nmotives + ri.nminors + ri.nindices, ri.nparams + rule.nfields,
         ri.nparams + ri.nmotives + ri.nminors, ri.nparams])
  let s ← get
  set { s with pubRows := s.pubRows.push cs, pubMap := s.pubMap.insert spec (.pub s.pubRows.size) }
  return .pub s.pubRows.size

partial def ctxRow (Γ : LCtx) : M Ref := do
  if let some r := (← get).ctxMemo[Γ]? then return r
  let r ← match Γ with
    | [] => push kCtxNil (cells 2 .zero [] 0 0 0 0 [0, 0, 0])
    | .cdecl x A :: Γ' => do
      let p ← ctxRow Γ'
      push (kCtxDecl 1) (cells 2 .zero [p] (← exprRow A) 0 0 0 [x, x + 1, 1])
    | .ldecl x A v :: Γ' => do
      let p ← ctxRow Γ'
      push (kCtxDecl 2) (cells 2 .zero [p] (← exprRow A) (← exprRow v) 0 0 [x, x + 1, 2])
  modify fun s => { s with ctxMemo := s.ctxMemo.insert Γ r }
  return r

/-- The membership row of `x` in `Γ`, and the row of its declaration. -/
partial def memRow (Γ : LCtx) (x : Nat) : M (Ref × Ref × LDecl) := do
  match Γ with
  | [] => throw s!"free variable {x} not in context"
  | d :: Γ' =>
    let g ← ctxRow Γ
    if d.id = x then
      let m ← push kMemHere (cells 3 g [g] 0 0 0 0 [x])
      return (m, g, d)
    else
      let (sub, drow, dd) ← memRow Γ' x
      let m ← push kMemThere (cells 3 g [drow, sub] 0 0 0 0 [x])
      return (m, drow, dd)

/-- The operation row `opApply tag k v cut e = result`. -/
partial def opRow (tag k : Nat) (v : Expr) (cut : Nat) (e : Expr) : M (Ref × Expr) := do
  let hv ← exprRow v
  let he ← exprRow e
  if let some r := (← get).opMemo[(tag, k, hv, cut, he)]? then return r
  let res := opApply tag k v cut e
  let hres ← exprRow res
  let mk := fun (ps : List Ref) => cells 4 .zero ps he hres hv 0 [tag, k, cut]
  let sub := fun (c : Nat) (x : Expr) => opRow tag k v c x
  let (rng, fvb) ← rangeOf he
  let row ← if tag ≤ 1 ∧ rng ≤ cut then push kOpKeep (mk [])
    else if tag = 2 ∧ fvb ≤ k then push kOpAbsKeep (mk []) else match e with
    | .bvar i =>
      if tag = 0 then
        if i < cut then push kInstBvarLt (mk [])
        else if i = cut then do
          let (r, _) ← opRow 1 cut (.bvar 0) 0 v
          push kInstBvarEq (mk [r])
        else push kInstBvarGt (mk [])
      else if tag = 1 then
        if i < cut then push kLiftBvarLt (mk []) else push kLiftBvarGe (mk [])
      else push kOpBvarAbs (mk [])
    | .fvar y =>
      if tag ≤ 1 then push kOpFvarKeep (mk [])
      else if y = k then push kAbsFvarEq (mk [])
      else if y < k then push kAbsFvarLt (mk [])
      else push kAbsFvarGt (mk [])
    | .sort _ => push (kOpLeaf 2) (mk [])
    | .const _ _ => push (kOpLeaf 3) (mk [])
    | .lit _ => push (kOpLeaf 8) (mk [])
    | .app f a => do
      let (r1, _) ← sub cut f; let (r2, _) ← sub cut a; push kOpApp (mk [r1, r2])
    | .lam A b => do
      let (r1, _) ← sub cut A; let (r2, _) ← sub (cut + 1) b; push (kOpBinder 5) (mk [r1, r2])
    | .forallE A b => do
      let (r1, _) ← sub cut A; let (r2, _) ← sub (cut + 1) b; push (kOpBinder 6) (mk [r1, r2])
    | .letE A x b => do
      let (r1, _) ← sub cut A; let (r2, _) ← sub cut x; let (r3, _) ← sub (cut + 1) b
      push kOpLet (mk [r1, r2, r3])
    | .proj _ _ x => do let (r1, _) ← sub cut x; push kOpProj (mk [r1])
  modify fun s => { s with opMemo := s.opMemo.insert (tag, k, hv, cut, he) (row, res) }
  return (row, res)

def absRow (x : Nat) (e : Expr) : M (Ref × Expr) := opRow 2 x (.bvar 0) 0 e
def instRow (v e : Expr) : M (Ref × Expr) := opRow 0 0 v 0 e

/-- Compose two adjacent application congruences under the same outer
application. Keep the chain right-associated so the next step can join
the same run. This only proposes a conversion for the checker below. -/
private def composeConv : ConvCert → ConvCert → ConvCert
  | .refl _, b => b
  | a, .refl _ => a
  | .trans a b, c => composeConv a (composeConv b c)
  | .congApp f a, .congApp g b => .congApp (composeConv f g) (composeConv a b)
  | .congApp f a, .trans (.congApp g b) c =>
    .trans (.congApp (composeConv f g) (composeConv a b)) c
  | a, b => .trans a b
termination_by structural c _ => c

private def fuseConv : ConvCert → ConvCert
  | .trans a b => composeConv (fuseConv a) (fuseConv b)
  | .symm a =>
    match fuseConv a with
    | .refl e => .refl e
    | .symm b => b
    | b => .symm b
  | .congApp a b => .congApp (fuseConv a) (fuseConv b)
  | .congLam x a b => .congLam x (fuseConv a) (fuseConv b)
  | .congForall x a b => .congForall x (fuseConv a) (fuseConv b)
  | .congProj s i a => .congProj s i (fuseConv a)
  | a => a

/-- Choose a congruence chain only at the exact original endpoints. -/
def compactConv (T : TCtx) (Γ : LCtx) (c : ConvCert) (A B : Expr) : ConvCert :=
  let fused := fuseConv c
  if checkConv T Γ fused = some (A, B) then fused else c

theorem compactConv_checked (T : TCtx) (Γ : LCtx) (c : ConvCert) (A B : Expr)
    (h : checkConv T Γ c = some (A, B)) :
    checkConv T Γ (compactConv T Γ c A B) = some (A, B) := by
  unfold compactConv
  dsimp only
  split <;> assumption

mutual
partial def convRow (env : Env) (Γ : LCtx) (c : ConvCert) : M (Ref × Expr × Expr) := do
  let g ← ctxRow Γ
  match c with
  | .refl e => do
    let h ← exprRow e
    return (← push kRefl (cells 0 g [] h h 0 0 []), e, e)
  | .symm c => do
    let (r, a, b) ← convRow env Γ c
    return (← push kSymm (cells 0 g [r] (← exprRow b) (← exprRow a) 0 0 []), b, a)
  | .trans c₁ c₂ => do
    let (r1, a, _) ← convRow env Γ c₁
    let (r2, _, b) ← convRow env Γ c₂
    return (← push kTrans (cells 0 g [r1, r2] (← exprRow a) (← exprRow b) 0 0 []), a, b)
  | .beta ty body arg => do
    let lhs := Expr.app (.lam ty body) arg
    let (r, res) ← instRow arg body
    return (← push kBeta (cells 0 g [r] (← exprRow lhs) (← exprRow res) 0 0 []), lhs, res)
  | .zetaLet ty v body => do
    let lhs := Expr.letE ty v body
    let (r, res) ← instRow v body
    return (← push kZetaLet (cells 0 g [r] (← exprRow lhs) (← exprRow res) 0 0 []), lhs, res)
  | .zetaFVar x => do
    let (m, d, dd) ← memRow Γ x
    match dd with
    | .ldecl _ _ v =>
      return (← push kZetaFVar (cells 0 g [m, d] (← exprRow (.fvar x)) (← exprRow v) 0 0 []), .fvar x, v)
    | _ => throw "zeta of a non-let variable"
  | .delta n us => do
    let p ← pubRow (.axConv n us) env
    let some (lps, v) := env.defnVal? n | throw "not a definition"
    let rhs := v.instLevels lps us
    return (← push kAxConv (cells 0 g [p] (← exprRow (.const n us)) (← exprRow rhs) 0 0 []), .const n us, rhs)
  | .iota rn us pre k cus cargs extra => do
    let some (lps, ri) := env.recInfo? rn | throw "not a recursor"
    let some rule := ri.rules.find? (fun rr => rr.ctor == k) | throw "no rule"
    let σ ← pubRow (.schema rn us k cus) env
    let rH : Expr := .const rn us
    let kH : Expr := .const k cus
    let rhs := rule.rhs.instLevels lps us
    let np := pre.length
    let m := ri.nparams + ri.nmotives + ri.nminors
    let dp := ri.nparams
    let mut w ← push kIStart (cells 5 .zero [σ] (← exprRow rH) (← exprRow rhs) (← exprRow kH) 0 [0])
    let mut L := rH
    let mut R := rhs
    let mut K := kH
    let mut j := 0
    for v in pre do
      let hv ← exprRow v
      if j < m then
        L := .app L v; R := .app R v
        w ← push kIPreSel (cells 5 .zero [σ, w] (← exprRow L) (← exprRow R) (← exprRow K) hv [j + 1])
      else
        L := .app L v
        w ← push kIPreUnsel (cells 5 .zero [σ, w] (← exprRow L) (← exprRow R) (← exprRow K) hv [j + 1])
      j := j + 1
    let mut i := 0
    for v in cargs do
      let hv ← exprRow v
      if i < dp then
        K := .app K v
        w ← push kICargDrop (cells 5 .zero [σ, w] (← exprRow L) (← exprRow R) (← exprRow K) hv [j + 1, np + dp])
      else
        K := .app K v; R := .app R v
        w ← push kICargSel (cells 5 .zero [σ, w] (← exprRow L) (← exprRow R) (← exprRow K) hv [j + 1, np + dp])
      j := j + 1; i := i + 1
    let lhs0 := Expr.app L K
    let mut row ← push kIota (cells 0 g [w, σ] (← exprRow lhs0) (← exprRow R) 0 0 [])
    let mut lhs := lhs0
    let mut rhs' := R
    for e in extra do
      let he ← exprRow e
      let rr ← push kRefl (cells 0 g [] he he 0 0 [])
      lhs := .app lhs e; rhs' := .app rhs' e
      row ← push kCongApp (cells 0 g [row, rr] (← exprRow lhs) (← exprRow rhs') 0 0 [])
    return (row, lhs, rhs')
  | .sortEq u v => do
    let a := Expr.sort u; let b := Expr.sort v
    return (← push kSortEq (cells 0 g [] (← exprRow a) (← exprRow b) 0 0 []), a, b)
  | .congApp c₁ c₂ => do
    let (r1, f, f') ← convRow env Γ c₁
    let (r2, a, a') ← convRow env Γ c₂
    let lhs := Expr.app f a; let rhs := Expr.app f' a'
    return (← push kCongApp (cells 0 g [r1, r2] (← exprRow lhs) (← exprRow rhs) 0 0 []), lhs, rhs)
  | .congLam x c₁ c₂ => convBinder env Γ g 5 x c₁ c₂
  | .congForall x c₁ c₂ => convBinder env Γ g 6 x c₁ c₂
  | .congProj s i c => do
    let (r, a, b) ← convRow env Γ c
    let lhs := Expr.proj s i a; let rhs := Expr.proj s i b
    return (← push kCongProj (cells 0 g [r] (← exprRow lhs) (← exprRow rhs) 0 0 []), lhs, rhs)
  | _ => throw "conversion step without a flat kind (projStruct, nat literals, constLevels, etaLam, proofIrrel)"

partial def convBinder (env : Env) (Γ : LCtx) (g : Ref) (t x : Nat) (c₁ c₂ : ConvCert) :
    M (Ref × Expr × Expr) := do
  let (r1, A, A') ← convRow env Γ c₁
  let Γ' := LDecl.cdecl x A :: Γ
  let g' ← ctxRow Γ'
  let (r3, b1, b2) ← convRow env Γ' c₂
  let (o1, B1) ← absRow x b1
  let (o2, B2) ← absRow x b2
  let mk := fun (a b : Expr) => if t = 5 then Expr.lam a b else Expr.forallE a b
  let lhs := mk A B1; let rhs := mk A' B2
  return (← push (kCongBinder t) (cells 0 g [r1, g', r3, o1, o2] (← exprRow lhs) (← exprRow rhs) 0 0 []),
    lhs, rhs)

/-- Reuse a typing judgment directly for identity transports. Otherwise
check the proposed chain at both original endpoints in this context. -/
partial def converted (env : Env) (Γ : LCtx) (c : TyCert) (cc : ConvCert) :
    M (Ref × Expr × Expr) := do
  let (r, e, A) ← tyRow env Γ c
  let T : TCtx := ⟨env, []⟩
  let some (A', B) := checkConv T Γ cc | throw "invalid conversion certificate"
  if A != A' then throw "conversion source differs from inferred type"
  let compact := (← get).compact
  if compact && A == B then return (r, e, A)
  let chosen := if compact then compactConv T Γ cc A B else cc
  let (rc, _, _) ← convRow env Γ chosen
  let g ← ctxRow Γ
  return (← push kTyConv (cells 1 g [r, rc] (← exprRow e) (← exprRow B) 0 0 []), e, B)

/-- A typing row for `e : A` whose `A` is a sort (`TyCert` followed by its sort conversion). -/
partial def sortRow (env : Env) (Γ : LCtx) (c : TyCert) (cs : ConvCert) : M (Ref × Expr × Level) := do
  let (r, A, S) ← converted env Γ c cs
  match S with
  | .sort u => return (r, A, u)
  | _ => throw "sort conversion does not end in a sort"

partial def tyRow (env : Env) (Γ : LCtx) (c : TyCert) : M (Ref × Expr × Expr) := do
  let g ← ctxRow Γ
  match c with
  | .fvar x => do
    let (m, d, dd) ← memRow Γ x
    return (← push kTyFvar (cells 1 g [m, d] (← exprRow (.fvar x)) (← exprRow dd.ty) 0 0 []), .fvar x, dd.ty)
  | .sort u => do
    let a := Expr.sort u; let b := Expr.sort (.succ u)
    return (← push kTySort (cells 1 g [] (← exprRow a) (← exprRow b) 0 0 []), a, b)
  | .const n us => do
    let p ← pubRow (.axTy n us) env
    let some ci := env.find? n | throw "unknown constant"
    let ty := ci.type.instLevels ci.lparams us
    return (← push kTyAx (cells 1 g [p] (← exprRow (.const n us)) (← exprRow ty) 0 0 []), .const n us, ty)
  | .app cf cpi ca cdom => do
    let (rfp, f, P) ← converted env Γ cf cpi
    let (rxa, x, _) ← converted env Γ ca cdom
    match P with
    | .forallE _ B =>
      let (ro, res) ← instRow x B
      let a := Expr.app f x
      return (← push kTyApp (cells 1 g [rfp, rxa, ro] (← exprRow a) (← exprRow res) 0 0 []), a, res)
    | _ => throw "function type is not a Π"
  | .lam x cA cs cb => do
    let (rA, A, _) ← sortRow env Γ cA cs
    let Γ' := LDecl.cdecl x A :: Γ
    let g' ← ctxRow Γ'
    let (rb, bx, Bx) ← tyRow env Γ' cb
    let (o1, b') ← absRow x bx
    let (o2, B') ← absRow x Bx
    let a := Expr.lam A b'; let b := Expr.forallE A B'
    return (← push kTyLam (cells 1 g [rA, g', rb, o1, o2] (← exprRow a) (← exprRow b) 0 0 []), a, b)
  | .forallE x cA cs cB cs₂ => do
    let (rA, A, u) ← sortRow env Γ cA cs
    let Γ' := LDecl.cdecl x A :: Γ
    let g' ← ctxRow Γ'
    let (rB, Bx, v) ← sortRow env Γ' cB cs₂
    let (o1, B') ← absRow x Bx
    let a := Expr.forallE A B'; let b := Expr.sort (.imax u v)
    return (← push kTyPi (cells 1 g [rA, g', rB, o1] (← exprRow a) (← exprRow b) 0 0 []), a, b)
  | .letE x cA cs cv cvA cb => do
    let (rA, A, _) ← sortRow env Γ cA cs
    let (rvA, v, _) ← converted env Γ cv cvA
    let Γ' := LDecl.ldecl x A v :: Γ
    let g' ← ctxRow Γ'
    let (rb, bx, Bx) ← tyRow env Γ' cb
    let (o1, b') ← absRow x bx
    let (o2, Bx') ← absRow x Bx
    let (o3, res) ← instRow v Bx'
    let a := Expr.letE A v b'
    return (← push kTyLet (cells 1 g [rA, rvA, g', rb, o1, o2, o3] (← exprRow a) (← exprRow res) 0 0 []),
      a, res)
  | .conv c cc => converted env Γ c cc
  | _ => throw "typing step without a flat kind (literals, projections)"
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

def resolve (npub : Nat) : Cell → Nat
  | .n v => v
  | .r (.pub i) => i
  | .r (.priv i) => npub + i
  | .r .zero => 0

/-- Flatten `cert : pf : goal` (closed, in `env`). The public fact rows are the facts the
certificate uses, in the order it first uses them; or, when `pubSpecs` is not empty, exactly
`pubSpecs` in that order (a fixed interface: the public prefix then does not depend on the proof,
and a certificate using a fact outside it is refused). Compact mode fuses congruences and
reuses identity judgments. Default mode preserves the pinned example witness. -/
def flatten (env : Env) (goal : Expr) (cert : TyCert) (minBitsF : Nat := 0)
    (pubSpecs : Array PubSpec := #[]) (compact : Bool := false) : Except String Flat := do
  let some (original, target) := checkTy ⟨env, []⟩ [] cert | throw "invalid typing certificate"
  if target != goal then throw "certificate does not conclude the goal"
  -- Discovery is unnecessary when the caller already fixed all public rows.
  let wanted ← if pubSpecs.isEmpty then do
    let (_, st) ← (tyRow env [] cert).run { compact }
    pure st.wanted
  else pure pubSpecs
  -- pass 2: public prefixes first; a fixed interface's facts before the goal, so the prefix of
  -- every statement over one interface is the same
  let pre : M (Nat × Nat) := do
    let _ ← lvlRow .zero
    if pubSpecs.isEmpty then
      let _ ← exprRow goal
      for spec in wanted do let _ ← pubRow spec env
      modify fun s => { s with sealed := true }
      return (0, 0)
    for spec in pubSpecs do let _ ← pubRow spec env
    let s ← get
    let _ ← exprRow goal
    modify fun s => { s with sealed := true }
    return (s.L.size, s.E.size)
  let ((ifaceL, ifaceE), st2) ← pre.run { compact }
  let pubL := st2.L.size; let pubE := st2.E.size; let pubF := st2.pubRows.size
  let ((top, pf, ty), st) ← (tyRow env [] cert).run st2
  if ty != goal || pf != original then throw "flattened judgment differs from certificate"
  let (nil, st) ← (ctxRow []).run st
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
  let padIdx ← (kindIdx kCtxNil).run' st
  let goalRow := cells 9 nil [top] (← (exprRow pf).run' st) (← (exprRow goal).run' st) 0 0 []
  let F := pubRows ++ privRows ++ Array.replicate (capF - nF) (pad.map res) ++ #[goalRow.map res]
  let kF := Array.replicate pubF none ++ st.priv.map (fun p => some p.2) ++
    Array.replicate (capF - nF) (some padIdx) ++ #[some 0]
  let goalH := (st.emap[goal]?).getD 0
  let pubIo := (L.extract 0 pubL).flatten ++ (E.extract 0 pubE).flatten ++ (F.extract 0 pubF).flatten ++ #[goalH]
  return ⟨sh, L, E, F, L.map (lvlKind · L), E.map exprKind, kF, pubIo, ifaceL, ifaceE, nF⟩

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
