/-
# PanZk.ZkLean.InductiveSynth — environments, positivity, and kernel-synthesized recursors

An inductive block is admitted from its types and constructor types only. The recursor type and
its reduction rules (`RecRule`) are **computed** here (`synthBlock`); a declaration has no field
through which a recursor rule could be supplied.

* **Strict positivity, after unfolding.** Each constructor field type is head-reduced
  (`headStep`: β, ζ, δ of definitions) before it is inspected, at every `Π` level. The number of
  head steps at each level comes from the certificate (`IndCert.steps`); the reduct is computed by
  the kernel, so whatever count is given, what is inspected is a reduct of the declared field.
  A field passes iff it does not mention the block, or is `Π ys, I params idx` with the block
  absent from `ys` and `idx` (no nested occurrences).
* **Universe constraint.** Every field's sort is `≤` the inductive's sort unless the inductive is
  a proposition (`isZero`).
* **Large elimination** (`smallOnlyOf`, Lean 4's `elim_only_at_universe_zero`): an inductive
  whose sort may be `0` eliminates only into `Prop` unless it is a single type with no
  constructor, or with one constructor whose every field is a proof or occurs as a result index.
  A recursor's motive sort is `Sort u` for a fresh parameter `u` exactly when large elimination is
  allowed, and `Prop` otherwise.
* **Projections** (`IndInfo.fieldProp`): a structure that may be a proposition records which
  fields are proofs; only those can be projected (`PanZk.ZkLean.ConvCert`).

The sort of each field is an input here (`IndCert.fieldLvls`); `PanZk.ZkLean.TypeCheckCert`
checks it with a typing certificate before admitting the block.
-/
import PanZk.ZkLean.LevelNorm

namespace PanZk.ZkLean

set_option autoImplicit false

/-! ## Environments -/

/-- `rec … (ctor params fields) ⟶ rhs params motives minors fields`. `rhs` is closed. -/
structure RecRule where
  ctor : Nat
  nfields : Nat
  rhs : Expr
  deriving DecidableEq, Repr, Inhabited

structure RecInfo where
  ind : Nat
  nparams : Nat
  nmotives : Nat
  nminors : Nat
  nindices : Nat
  rules : List RecRule
  largeElim : Bool
  deriving DecidableEq, Repr, Inhabited

structure IndInfo where
  nparams : Nat
  nindices : Nat
  ctors : List Nat
  block : List Nat
  isRec : Bool
  resultLevel : Level
  /-- Per field of the unique constructor (structure-like types): is the field a proof? -/
  fieldProp : List Bool
  deriving DecidableEq, Repr, Inhabited

inductive ConstKind where
  | defn (val : Expr)
  | thm (val : Expr)
  | induct (info : IndInfo)
  | ctor (ind : Nat) (cidx nparams nfields : Nat)
  | recursor (info : RecInfo)
  deriving DecidableEq, Repr, Inhabited

structure ConstInfo where
  name : Nat
  lparams : List Nat
  type : Expr
  kind : ConstKind
  deriving DecidableEq, Repr, Inhabited

/-- A kernel environment. There is no axiom kind: `sorryAx` (or any other postulate) cannot be
declared. `natIds = some (Nat, Nat.zero, Nat.succ)` once `Nat` is registered for literals. -/
structure Env where
  consts : List ConstInfo
  natIds : Option (Nat × Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

def Env.empty : Env := ⟨[], none⟩

def Env.find? (env : Env) (c : Nat) : Option ConstInfo := env.consts.find? (fun ci => ci.name == c)

def Env.contains (env : Env) (c : Nat) : Bool := (env.find? c).isSome

def Env.defnVal? (env : Env) (c : Nat) : Option (List Nat × Expr) :=
  match env.find? c with
  | some ⟨_, lps, _, .defn v⟩ => some (lps, v)
  | _ => none

def Env.indInfo? (env : Env) (c : Nat) : Option IndInfo :=
  match env.find? c with
  | some ⟨_, _, _, .induct i⟩ => some i
  | _ => none

def Env.recInfo? (env : Env) (c : Nat) : Option (List Nat × RecInfo) :=
  match env.find? c with
  | some ⟨_, lps, _, .recursor r⟩ => some (lps, r)
  | _ => none

/-- A structure-like inductive (one constructor, no indices, not recursive): its info and its
constructor's name. -/
def Env.structInfo? (env : Env) (s : Nat) : Option (IndInfo × Nat) :=
  match env.indInfo? s with
  | some i =>
    match i.ctors with
    | [k] => if i.nindices = 0 ∧ i.isRec = false then some (i, k) else none
    | _ => none
  | none => none

/-! ## Deterministic head reduction -/

/-- One weak-head step: β at the head, ζ of a head `let`, or δ of a head definition. -/
def headStep (env : Env) : Expr → Option Expr
  | .app f a =>
    match f with
    | .lam _ b => some (Expr.inst1 b a)
    | _ => (headStep env f).map (fun f' => .app f' a)
  | .letE _ v b => some (Expr.inst1 b v)
  | .const c us =>
    match env.defnVal? c with
    | some (lps, v) => if us.length = lps.length then some (Expr.instLevels lps us v) else none
    | none => none
  | _ => none

/-- At most `n` head steps (fewer if the term is head-normal). -/
def whnfN (env : Env) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match headStep env e with
    | some e' => whnfN env n e'
    | none => e

/-! ## Inductive blocks -/

structure IndTypeDecl where
  name : Nat
  type : Expr
  ctors : List (Nat × Expr)
  recName : Nat
  deriving DecidableEq, Repr, Inhabited

structure IndBlock where
  lparams : List Nat
  nparams : Nat
  types : List IndTypeDecl
  deriving DecidableEq, Repr, Inhabited

/-- Admission certificate data used by synthesis: per type, per constructor, per field, the head
step counts at each `Π` level of the field type, and the field's sort. -/
structure IndCert where
  steps : List (List (List (List Nat)))
  fieldLvls : List (List (List Level))
  deriving DecidableEq, Repr, Inhabited

inductive FieldKind where
  | plain
  /-- `Π ys, I_m params idx`: block position `m`, the opened `ys` and the indices. -/
  | recur (m : Nat) (ys : List (Nat × Expr)) (idx : List Expr)
  deriving DecidableEq, Repr, Inhabited

def mentionsAny (names : List Nat) (e : Expr) : Bool := e.consts.any (fun c => names.contains c)

def indexOf? (names : List Nat) (c : Nat) : Option Nat :=
  go names 0
where
  go : List Nat → Nat → Option Nat
    | [], _ => none
    | n :: ns, i => if n = c then some i else go ns (i + 1)

/-- `I_m lvls params idx` with the block absent from `idx`. -/
def validIndApp (names : List Nat) (nidx : List Nat) (lvls : List Level) (ps : List Expr)
    (ys : List (Nat × Expr)) (τ : Expr) : Option FieldKind :=
  match Expr.getAppFnArgs τ with
  | (.const c us, args) =>
    match indexOf? names c, nidx[indexOf? names c |>.getD 0]? with
    | some m, some ni =>
      if us = lvls ∧ args.length = ps.length + ni ∧ args.take ps.length = ps ∧
          (args.drop ps.length).all (fun a => !mentionsAny names a) then
        some (.recur m ys (args.drop ps.length))
      else none
    | _, _ => none
  | _ => none

/-- Strict positivity of one field type. `steps[k]` head steps are taken at `Π` level `k`;
returns the field's kind and the next fresh variable. -/
def posField (env : Env) (names : List Nat) (nidx : List Nat) (lvls : List Level)
    (ps : List Expr) : List Nat → Nat → List (Nat × Expr) → Expr → Option (FieldKind × Nat)
  | [], fresh, ys, τ =>
    if !mentionsAny names τ then some (.plain, fresh)
    else (validIndApp names nidx lvls ps ys τ).map (·, fresh)
  | n :: rest, fresh, ys, τ =>
    let τ' := whnfN env n τ
    if !mentionsAny names τ' then some (.plain, fresh)
    else
      match τ' with
      | .forallE dom body =>
        if mentionsAny names dom then none
        else posField env names nidx lvls ps rest (fresh + 1) (ys ++ [(fresh, dom)])
          (Expr.inst1 body (.fvar fresh))
      | _ => (validIndApp names nidx lvls ps ys τ').map (·, fresh)

/-- A constructor after analysis: opened fields, their kinds, and the result indices. -/
structure CtorAn where
  name : Nat
  type : Expr
  fields : List (Nat × Expr)
  kinds : List FieldKind
  idx : List Expr
  deriving DecidableEq, Repr, Inhabited

def fvars (tel : List (Nat × Expr)) : List Expr := tel.map (fun p => .fvar p.1)

/-- Classify every field of a constructor. -/
def kindsOf (env : Env) (names : List Nat) (nidx : List Nat) (lvls : List Level) (ps : List Expr) :
    List (Nat × Expr) → List (List Nat) → Nat → Option (List FieldKind × Nat)
  | [], [], fresh => some ([], fresh)
  | (_, τ) :: fs, st :: sts, fresh => do
    let (k, fresh) ← posField env names nidx lvls ps st fresh [] τ
    let (ks, fresh) ← kindsOf env names nidx lvls ps fs sts fresh
    pure (k :: ks, fresh)
  | _, _, _ => none

/-- Analyze constructor `(name, ct)` of block type `j`, its parameters opened as `ps`. -/
def analyzeCtor (env : Env) (names : List Nat) (nidx : List Nat) (lvls : List Level)
    (ps : List (Nat × Expr)) (j : Nat) (steps : List (List Nat)) (fresh : Nat)
    (nc : Nat × Expr) : Option (CtorAn × Nat) := do
  let (name, ct) := nc
  let (cps, rest) ← Expr.openPis ps.length 0 ct
  guard (cps = ps)
  let (fields, result) ← Expr.openPis (Expr.piArity rest) fresh rest
  let fresh := fresh + fields.length
  let (ks, fresh) ← kindsOf env names nidx lvls (fvars ps) fields steps fresh
  let ni ← nidx[j]?
  let jn ← names[j]?
  match Expr.getAppFnArgs result with
  | (.const c us, args) =>
    guard (c = jn ∧ us = lvls ∧ args.length = ps.length + ni ∧ args.take ps.length = fvars ps)
    let idx := args.drop ps.length
    guard (idx.all (fun a => !mentionsAny names a))
    pure (⟨name, ct, fields, ks, idx⟩, fresh)
  | _ => none

def analyzeCtors (env : Env) (names : List Nat) (nidx : List Nat) (lvls : List Level)
    (ps : List (Nat × Expr)) (j : Nat) :
    List (Nat × Expr) → List (List (List Nat)) → Nat → Option (List CtorAn × Nat)
  | [], [], fresh => some ([], fresh)
  | c :: cs, st :: sts, fresh => do
    let (a, fresh) ← analyzeCtor env names nidx lvls ps j st fresh c
    let (as, fresh) ← analyzeCtors env names nidx lvls ps j cs sts fresh
    pure (a :: as, fresh)
  | _, _, _ => none

/-- An opened block type: name, its indices, its sort level, and its constructors. -/
structure TypeAn where
  decl : IndTypeDecl
  idx : List (Nat × Expr)
  level : Level
  ctors : List CtorAn
  deriving Repr, Inhabited

def openTypes (ps : List (Nat × Expr)) : List IndTypeDecl → Nat → Option (List (List (Nat × Expr) × Level) × Nat)
  | [], fresh => some ([], fresh)
  | t :: ts, fresh => do
    let (tps, rest) ← Expr.openPis ps.length 0 t.type
    guard (tps = ps)
    let (idx, s) ← Expr.openPis (Expr.piArity rest) fresh rest
    let l ← match s with
      | .sort l => some l
      | _ => none
    let (more, fresh) ← openTypes ps ts (fresh + idx.length)
    pure ((idx, l) :: more, fresh)

def analyzeTypes (env : Env) (names : List Nat) (nidx : List Nat) (lvls : List Level)
    (ps : List (Nat × Expr)) : List IndTypeDecl → List (List (Nat × Expr) × Level) →
    List (List (List (List Nat))) → Nat → Nat → Option (List TypeAn × Nat)
  | [], [], [], _, fresh => some ([], fresh)
  | t :: ts, (idx, l) :: os, st :: sts, j, fresh => do
    let (cs, fresh) ← analyzeCtors env names nidx lvls ps j t.ctors st fresh
    let (more, fresh) ← analyzeTypes env names nidx lvls ps ts os sts (j + 1) fresh
    pure (⟨t, idx, l, cs⟩ :: more, fresh)
  | _, _, _, _, _ => none

/-- Allocate one fresh variable per item. -/
def allocate {α : Type} : List α → Nat → List (Nat × α) × Nat
  | [], fresh => ([], fresh)
  | a :: as, fresh => let (r, f) := allocate as (fresh + 1); ((fresh, a) :: r, f)

/-- The universe constraint: each field's sort fits in the inductive's (or the type is a Prop). -/
def fieldsFit (level : Level) (ls : List Level) : Bool :=
  Level.isZero level || ls.all (fun l => Level.leq l level)

/-- The minor premise of one constructor, with the opened induction hypotheses. -/
def minorOf (lvls : List Level) (ps : List (Nat × Expr)) (motive : Nat → Expr)
    (jMotive : Expr) (c : CtorAn) (ihIds : List Nat) : Expr × List (Nat × Expr) :=
  let recs := (c.fields.zip c.kinds).filterMap (fun fk =>
    match fk.2 with
    | .recur m ys idx => some (fk.1.1, m, ys, idx)
    | .plain => none)
  let ihs := (ihIds.zip recs).map (fun ir =>
    let (ih, f, m, ys, idx) := ir
    (ih, Expr.mkPis ys (Expr.mkApps (motive m) (idx ++ [Expr.mkApps (.fvar f) (fvars ys)]))))
  let ctorApp := Expr.mkApps (.const c.name lvls) (fvars ps ++ fvars c.fields)
  (Expr.mkPis (c.fields ++ ihs) (Expr.mkApps jMotive (c.idx ++ [ctorApp])), ihs)

/-- The block's sort level, from the declared types alone. -/
def blockLevel (blk : IndBlock) : Option Level := do
  let t0 ← blk.types.head?
  let (ps, _) ← Expr.openPis blk.nparams 0 t0.type
  let (opened, _) ← openTypes ps blk.types blk.nparams
  (opened.head?).map (·.2)

/-- The single constructor `ct` permits large elimination: each field is a proof (its sort
`ls[i]` is `0`) or occurs as an index of the constructor's result type. -/
def singleCtorLarge (nparams : Nat) (ct : Expr) (ls : List Level) : Bool :=
  match Expr.openPis nparams 0 ct with
  | some (_, rest) =>
    match Expr.openPis (Expr.piArity rest) nparams rest with
    | some (fields, result) =>
      let idx := (Expr.getAppFnArgs result).2.drop nparams
      fields.length == ls.length &&
        (fields.zip ls).all (fun fl => Level.isZero fl.2 || idx.contains (.fvar fl.1.1))
    | none => false
  | none => false

/-- Lean 4's `elim_only_at_universe_zero`: eliminate only into `Prop`. Depends on the block's
declared types and constructors, and on the certified field sorts only in the single-constructor
case. -/
def smallOnlyOf (blk : IndBlock) (cert : IndCert) : Bool :=
  match blockLevel blk with
  | none => true
  | some level =>
    if Level.isNeverZero level then false
    else if blk.types.length > 1 then true
    else
      match (blk.types.head?.map (·.ctors)).getD [], cert.fieldLvls.head?.getD [] with
      | [], _ => false
      | [(_, ct)], [ls] => !singleCtorLarge blk.nparams ct ls
      | _, _ => true

/-- The analysis of a whole block. -/
structure BlockAn where
  ps : List (Nat × Expr)
  level : Level
  tys : List TypeAn
  fresh : Nat
  deriving Repr, Inhabited

/-- Open and check the block: shared parameters, sorts, strict positivity, the universe
constraint, and the shape of the certified field sorts. -/
def analyzeBlock (env : Env) (blk : IndBlock) (cert : IndCert) : Option BlockAn := do
  let names := blk.types.map (·.name)
  let lvls := blk.lparams.map Level.param
  let t0 ← blk.types.head?
  let (ps, _) ← Expr.openPis blk.nparams 0 t0.type
  let (opened, fresh) ← openTypes ps blk.types blk.nparams
  let nidx := opened.map (·.1.length)
  let level ← (opened.head?).map (·.2)
  guard (opened.all (fun o => Level.equiv o.2 level))
  let (tys, fresh) ← analyzeTypes env names nidx lvls ps blk.types opened cert.steps 0 fresh
  guard (cert.fieldLvls.length = tys.length)
  guard ((tys.zip cert.fieldLvls).all (fun tl =>
    tl.1.ctors.length = tl.2.length &&
      (tl.1.ctors.zip tl.2).all (fun cl => cl.1.fields.length = cl.2.length && fieldsFit level cl.2)))
  pure ⟨ps, level, tys, fresh⟩

/-- The environment entries of an analyzed block: inductive types, constructors, and the
synthesized recursors with their rules. -/
def emitBlock (blk : IndBlock) (cert : IndCert) (a : BlockAn) : List ConstInfo :=
  let ps := a.ps
  let tys := a.tys
  let fresh := a.fresh
  let level := a.level
  let lvls := blk.lparams.map Level.param
  let ctorsAll := tys.flatMap (·.ctors)
  let smallOnly := smallOnlyOf blk cert
  let u := blk.lparams.foldl (· + ·) 0 + 1
  let recLps := if smallOnly then blk.lparams else u :: blk.lparams
  let recLvls := recLps.map Level.param
  let elimSort : Expr := .sort (if smallOnly then .zero else .param u)
  let (majors, fresh) := allocate tys fresh
  let (motives, fresh) := allocate tys fresh
  let motiveOf : Nat → Expr := fun m => (motives[m]?.map (fun p => Expr.fvar p.1)).getD (.bvar 0)
  let majorTy : TypeAn → Expr := fun t =>
    Expr.mkApps (.const t.decl.name lvls) (fvars ps ++ fvars t.idx)
  let motiveTel := (motives.zip majors).map (fun mm =>
    let t := mm.1.2
    (mm.1.1, Expr.mkPis (t.idx ++ [(mm.2.1, majorTy t)]) elimSort))
  let numRec := ctorsAll.foldl (fun n c => n + (c.kinds.filter (· != .plain)).length) 0
  let (ihIdsFlat, fresh) := allocate (List.replicate numRec ()) fresh
  let (minorIds, _) := allocate ctorsAll fresh
  let tyOfCtor : Nat → Nat := fun k =>
    ((tys.zipIdx.find? (fun ti => ti.1.ctors.any (·.name == k))).map (·.2)).getD 0
  let rec splitIhs (cs : List CtorAn) (ids : List Nat) : List (List Nat) :=
    match cs with
    | [] => []
    | c :: cs =>
      let n := (c.kinds.filter (· != .plain)).length
      ids.take n :: splitIhs cs (ids.drop n)
  let ihIdsPer := splitIhs ctorsAll (ihIdsFlat.map (·.1))
  let minorData := (minorIds.zip ihIdsPer).map (fun mi =>
    let c := mi.1.2
    let (ty, ihs) := minorOf lvls ps motiveOf (motiveOf (tyOfCtor c.name)) c mi.2
    (mi.1.1, c, ty, ihs))
  let minorTel := minorData.map (fun d => (d.1, d.2.2.1))
  let head := ps ++ motiveTel ++ minorTel
  let names := blk.types.map (·.name)
  let isRec := ctorsAll.any (fun c => c.kinds.any (· != .plain))
  let recOf : Nat → Nat := fun m => ((tys[m]?).map (·.decl.recName)).getD 0
  let mkRule (d : Nat × CtorAn × Expr × List (Nat × Expr)) : RecRule :=
    let (minorId, c, _, ihs) := d
    let recs := (c.fields.zip c.kinds).filterMap (fun fk =>
      match fk.2 with
      | .recur m ys idx => some (fk.1.1, m, ys, idx)
      | .plain => none)
    let ihVals := (ihs.zip recs).map (fun ir =>
      let (_, f, m, ys, idx) := ir
      Expr.mkLams ys (Expr.mkApps (.const (recOf m) recLvls)
        (fvars head ++ idx ++ [Expr.mkApps (.fvar f) (fvars ys)])))
    ⟨c.name, c.fields.length,
      Expr.mkLams (head ++ c.fields) (Expr.mkApps (.fvar minorId) (fvars c.fields ++ ihVals))⟩
  tys.zipIdx.flatMap (fun ti =>
    let (t, j) := ti
    let major := majors[j]?.map (·.1) |>.getD 0
    let indInfo : IndInfo :=
      ⟨blk.nparams, t.idx.length, t.ctors.map (·.name), names, isRec, level,
        match t.ctors, (cert.fieldLvls[j]?).getD [] with
        | [_], [ls] => ls.map Level.isZero
        | _, _ => []⟩
    let indEntry : ConstInfo := ⟨t.decl.name, blk.lparams, t.decl.type, .induct indInfo⟩
    let ctorEntries : List ConstInfo := t.ctors.zipIdx.map (fun ci =>
      ⟨ci.1.name, blk.lparams, ci.1.type, .ctor t.decl.name ci.2 blk.nparams ci.1.fields.length⟩)
    let recTy := Expr.mkPis (head ++ t.idx ++ [(major, majorTy t)])
      (Expr.mkApps (motiveOf j) (fvars t.idx ++ [.fvar major]))
    let rules := (minorData.filter (fun d => tyOfCtor d.2.1.name == j)).map mkRule
    let recEntry : ConstInfo := ⟨t.decl.recName, recLps, recTy,
      .recursor ⟨t.decl.name, blk.nparams, tys.length, ctorsAll.length, t.idx.length, rules,
        !smallOnly⟩⟩
    indEntry :: ctorEntries ++ [recEntry])

/-- Synthesize the block's environment entries. -/
def synthBlock (env : Env) (blk : IndBlock) (cert : IndCert) : Option (List ConstInfo) :=
  (analyzeBlock env blk cert).map (emitBlock blk cert)

/-- **Recursors obey the large-elimination guard.** Every recursor `synthBlock` emits allows
large elimination exactly when `smallOnlyOf` does not forbid it, and a small-only recursor has
no extra universe parameter (its motive is `Prop`-valued). -/
theorem synthBlock_recursor_guard (env : Env) (blk : IndBlock) (cert : IndCert)
    (entries : List ConstInfo) (h : synthBlock env blk cert = some entries) :
    ∀ ci ∈ entries, ∀ ri : RecInfo, ci.kind = .recursor ri →
      ri.largeElim = !smallOnlyOf blk cert ∧
        (smallOnlyOf blk cert = true → ci.lparams = blk.lparams) := by
  simp only [synthBlock, Option.map_eq_some_iff] at h
  obtain ⟨a, _, rfl⟩ := h
  intro ci hci ri hk
  simp only [emitBlock, List.mem_flatMap, List.mem_cons, List.mem_append, List.mem_map,
    ] at hci
  obtain ⟨⟨t, j⟩, _, hci⟩ := hci
  rcases hci with (rfl | ⟨⟨c, k⟩, _, rfl⟩) | hrec
  · simp at hk
  · simp at hk
  · simp only [List.not_mem_nil, or_false] at hrec
    subst hrec
    simp only [ConstKind.recursor.injEq] at hk
    subst hk
    refine ⟨rfl, fun hs => ?_⟩
    simp [hs]

end PanZk.ZkLean
