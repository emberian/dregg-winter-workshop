-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import PanZk.ZkLean.InductiveSynth

/-!
# PanZk.ZkLean.EnvExport — a ZkLean environment as a lean4export file

`exportEnv` prints the declarations of an `Env`, in both formats that other checkers read: `ndjson` (3.1.0, for `con-ron` and `nanoda`) and
`text` (0.1.4, for `panzk_zkvm::zolean_export`). What is printed is the environment itself and not the Lean declarations it was made from, so a
checker that accepts the file has checked the terms whose hashes a genesis root commits.

`renumber` gives the constants the numbers `1, 2, ..` in the order they are printed, as the Rust loader numbers them.
-/

namespace PanZk.ZkLean.EnvExport

open PanZk.ZkLean

deriving instance Hashable for PanZk.ZkLean.Level
deriving instance Hashable for PanZk.ZkLean.Lit
deriving instance Hashable for PanZk.ZkLean.Expr

structure St where
  text : Array String := #["0.1.4"]
  ndjson : Array String := #["{\"meta\":{\"exporter\":{\"name\":\"panzk\",\"version\":\"1\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"" ++
    Lean.versionString ++ "\"}}}"]
  names : Std.HashMap Lean.Name Nat := ({} : Std.HashMap Lean.Name Nat).insert .anonymous 0
  levels : Std.HashMap Level Nat := ({} : Std.HashMap Level Nat).insert .zero 0
  exprs : Std.HashMap Expr Nat := {}
  rules : Nat := 0

abbrev W := ReaderT (Nat → Lean.Name) (StateT St (Except String))

def put (text ndjson : String) : W Unit := modify fun s => { s with text := s.text.push text, ndjson := s.ndjson.push ndjson }

def nats (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"
def words (xs : List Nat) : String := String.join (xs.map fun x => s!" {x}")

partial def name (n : Lean.Name) : W Nat := do
  if let some i := (← get).names[n]? then return i
  let fresh : W Nat := do
    let i := (← get).names.size
    modify fun s => { s with names := s.names.insert n i }
    return i
  match n with
  | .anonymous => return 0
  | .str p s =>
    let p ← name p
    let i ← fresh
    put s!"{i} #NS {p} {s}" s!"\{\"in\":{i},\"str\":\{\"pre\":{p},\"str\":{(Lean.Json.str s).compress}}}"
    return i
  | .num p k =>
    let p ← name p
    let i ← fresh
    put s!"{i} #NI {p} {k}" s!"\{\"in\":{i},\"num\":\{\"i\":{k},\"pre\":{p}}}"
    return i

def param (p : Nat) : W Nat := name (.mkSimple s!"u{p}")

partial def level (l : Level) : W Nat := do
  if let some i := (← get).levels[l]? then return i
  let (t, j) ← match l with
    | .zero => pure ("#U0", "")
    | .succ a => do let a ← level a; pure (s!"#US {a}", s!"\"succ\":{a}")
    | .max a b => do let a ← level a; let b ← level b; pure (s!"#UM {a} {b}", s!"\"max\":[{a},{b}]")
    | .imax a b => do let a ← level a; let b ← level b; pure (s!"#UIM {a} {b}", s!"\"imax\":[{a},{b}]")
    | .param p => do let p ← param p; pure (s!"#UP {p}", s!"\"param\":{p}")
  let i := (← get).levels.size
  modify fun s => { s with levels := s.levels.insert l i }
  put s!"{i} {t}" s!"\{\"il\":{i},{j}}"
  return i

partial def expr (e : Expr) : W Nat := do
  if let some i := (← get).exprs[e]? then return i
  let binder := fun (tag key : String) (a b : Expr) => do
    let x ← name `x
    let a ← expr a
    let b ← expr b
    return (s!"{tag} #BD {x} {a} {b}", s!"\"{key}\":\{\"binderInfo\":\"default\",\"body\":{b},\"name\":{x},\"type\":{a}}")
  let (t, j) ← match e with
    | .bvar i => pure (s!"#EV {i}", s!"\"bvar\":{i}")
    | .fvar _ => throw "a free variable in a declaration"
    | .sort u => do let u ← level u; pure (s!"#ES {u}", s!"\"sort\":{u}")
    | .const c us => do
      let c ← name ((← read) c)
      let us ← us.mapM level
      pure (s!"#EC {c}{words us}", s!"\"const\":\{\"name\":{c},\"us\":{nats us}}")
    | .app f a => do let f ← expr f; let a ← expr a; pure (s!"#EA {f} {a}", s!"\"app\":\{\"arg\":{a},\"fn\":{f}}")
    | .lam a b => binder "#EL" "lam" a b
    | .forallE a b => binder "#EP" "forallE" a b
    | .letE a v b => do
      let x ← name `x
      let a ← expr a; let v ← expr v; let b ← expr b
      pure (s!"#EZ {x} {a} {v} {b}", s!"\"letE\":\{\"body\":{b},\"name\":{x},\"nondep\":false,\"type\":{a},\"value\":{v}}")
    | .lit (.natVal n) => pure (s!"#ELN {n}", s!"\"natVal\":\"{n}\"")
    | .proj s i x => do
      let s ← name ((← read) s)
      let x ← expr x
      pure (s!"#EJ {s} {i} {x}", s!"\"proj\":\{\"idx\":{i},\"struct\":{x},\"typeName\":{s}}")
  let i := (← get).exprs.size
  modify fun s => { s with exprs := s.exprs.insert e i }
  put s!"{i} {t}" s!"\{\"ie\":{i},{j}}"
  return i

/-- Print the declaration of `c`. A constructor or a recursor is printed with its type. `height` orders unfoldings. -/
def decl (env : Env) (height c : Nat) : W Unit := do
  let find := fun c => match env.find? c with | some ci => pure ci | none => throw s!"constant {c} is not declared"
  let ci ← find c
  let nm := fun c => do name ((← read) c)
  match ci.kind with
  | .ctor .. | .recursor _ => return
  | .defn v =>
    let n ← nm c; let t ← expr ci.type; let v ← expr v; let us ← ci.lparams.mapM param
    put s!"#DEF {n} {t} {v} R {height}{words us}"
      s!"\{\"def\":\{\"all\":[{n}],\"hints\":\{\"regular\":{height}},\"levelParams\":{nats us},\"name\":{n},\"safety\":\"safe\",\"type\":{t},\"value\":{v}}}"
  | .thm v =>
    let n ← nm c; let t ← expr ci.type; let v ← expr v; let us ← ci.lparams.mapM param
    put s!"#THM {n} {t} {v}{words us}" s!"\{\"thm\":\{\"all\":[{n}],\"levelParams\":{nats us},\"name\":{n},\"type\":{t},\"value\":{v}}}"
  | .induct ii =>
    unless ii.block == [c] do throw s!"constant {c}: a mutual block"
    let n ← nm c; let t ← expr ci.type; let us ← ci.lparams.mapM param; let ks ← ii.ctors.mapM nm
    let b := fun (x : Bool) => if x then 1 else 0
    let mut text := #[s!"#IND {n} {t} {ii.nparams} {ii.nindices} 1 {n} {ks.length}{words ks} {b ii.isRec} 0 0 0{words us}"]
    let types := s!"\{\"all\":[{n}],\"ctors\":{nats ks},\"isRec\":{ii.isRec},\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":{nats us},\"name\":{n},\"numIndices\":{ii.nindices},\"numNested\":0,\"numParams\":{ii.nparams},\"type\":{t}}"
    let mut ctors := #[]
    let mut fields := 0
    for k in ii.ctors do
      let kci ← find k
      let .ctor _ cidx np nf := kci.kind | throw s!"constant {k} is not a constructor"
      let kn ← nm k; let kt ← expr kci.type
      fields := nf
      text := text.push s!"#CTOR {kn} {kt} {n} {cidx} {np} {nf}{words us}"
      ctors := ctors.push s!"\{\"cidx\":{cidx},\"induct\":{n},\"isUnsafe\":false,\"levelParams\":{nats us},\"name\":{kn},\"numFields\":{nf},\"numParams\":{np},\"type\":{kt}}"
    let isK := ii.resultLevel == .zero && ii.ctors.length == 1 && fields == 0
    let mut recs := #[]
    for r in env.consts do
      let .recursor ri := r.kind | continue
      unless ri.ind == c do continue
      let rn ← nm r.name; let rt ← expr r.type; let rus ← r.lparams.mapM param
      let mut ids := []
      let mut rules := #[]
      for rule in ri.rules do
        let k ← nm rule.ctor; let rhs ← expr rule.rhs
        let i := (← get).rules
        modify fun s => { s with rules := i + 1, text := s.text.push s!"{i} #RR {k} {rule.nfields} {rhs}" }
        ids := ids ++ [i]
        rules := rules.push s!"\{\"ctor\":{k},\"nfields\":{rule.nfields},\"rhs\":{rhs}}"
      text := text.push s!"#REC {rn} {rt} 1 {n} {ri.nparams} {ri.nindices} {ri.nmotives} {ri.nminors} {ids.length}{words ids} {b isK}{words rus}"
      recs := recs.push s!"\{\"all\":[{n}],\"isUnsafe\":false,\"k\":{isK},\"levelParams\":{nats rus},\"name\":{rn},\"numIndices\":{ri.nindices},\"numMinors\":{ri.nminors},\"numMotives\":{ri.nmotives},\"numParams\":{ri.nparams},\"rules\":[{",".intercalate rules.toList}],\"type\":{rt}}"
    modify fun s => { s with text := s.text ++ text, ndjson := s.ndjson.push s!"\{\"inductive\":\{\"ctors\":[{",".intercalate ctors.toList}],\"recs\":[{",".intercalate recs.toList}],\"types\":[{types}]}}" }

/-- The constants `order` of `env` with their Lean names, as `(text, ndjson)`. -/
def exportEnv (env : Env) (order : List (Lean.Name × Nat)) : Except String (String × String) := do
  let nm := fun c => match order.find? (·.2 == c) with | some (n, _) => n | none => .num `missing c
  let run : W Unit := order.zipIdx.forM fun ((_, c), i) => decl env (i + 1) c
  let (_, s) ← (run.run nm).run {}
  let join := fun (ls : Array String) => String.join (ls.toList.map (· ++ "\n"))
  return (join s.text, join s.ndjson)

/-- `e` with its constants renamed. -/
def rename (f : Nat → Nat) : Expr → Expr
  | .const c us => .const (f c) us
  | .app a b => .app (rename f a) (rename f b)
  | .lam a b => .lam (rename f a) (rename f b)
  | .forallE a b => .forallE (rename f a) (rename f b)
  | .letE a v b => .letE (rename f a) (rename f v) (rename f b)
  | .proj s i x => .proj (f s) i (rename f x)
  | e => e

/-- The environment with the constant at place `i` of `order` named `i + 1`. -/
def renumber (env : Env) (order : List Nat) : Env :=
  let f := fun c => (order.idxOf c) + 1
  let kind : ConstKind → ConstKind
    | .defn v => .defn (rename f v)
    | .thm v => .thm (rename f v)
    | .induct ii => .induct { ii with ctors := ii.ctors.map f, block := ii.block.map f }
    | .ctor i k np nf => .ctor (f i) k np nf
    | .recursor ri => .recursor { ri with ind := f ri.ind, rules := ri.rules.map fun r => { r with ctor := f r.ctor, rhs := rename f r.rhs } }
  ⟨env.consts.map fun ci => ⟨f ci.name, ci.lparams, rename f ci.type, kind ci.kind⟩, env.natIds.map fun (n, z, s) => (f n, f z, f s)⟩

end PanZk.ZkLean.EnvExport
