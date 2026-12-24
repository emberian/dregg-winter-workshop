-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBase

/-!
# `hol_base.txt`: HOL4's base as the receiver of HOL certificates reads it

`panzk_zkvm::zolean::hol_to_lean` admits a HOL4 theorem over the base as `HolToLeanBridge.hol4Run_admits` says. It has
to know four things, and this file prints them from the definitions the theorem is about: the declarations of
`HolBaseEnv.baseEnv` (`decl`: number, kind, type and a definition's value; the proofs of the theorems stay here, where the kernel
checked them), the type operators (`op`: name, arguments, and the constants of the type and of an element of it), the reading of the constants (`const`: `HolBase.base`; a
name, a number, the type variables whose types and whose elements it takes, and the generic type), and the axioms (`axiom`: `HolBase.axioms`). Expressions, types and terms
are in prefix notation, one token a word.
-/

namespace PanZk.ZkHol.HolBaseEmit

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkLean
open PanZk.ZkHol.HolToLean
open PanZk.ZkHol.HolBaseEnv

set_option autoImplicit false

/-- `P` and `T` are `Prop` and `Type`; `?` is what no declaration here has. -/
def expr : Expr → List String
  | .sort .zero => ["P"]
  | .sort (.succ .zero) => ["T"]
  | .bvar i => ["b", toString i]
  | .const n [] => ["c", toString n]
  | .app f a => "@" :: expr f ++ expr a
  | .lam t b => "\\" :: expr t ++ expr b
  | .forallE t b => "!" :: expr t ++ expr b
  | _ => ["?"]

def name (n : OTName) : String := ".".intercalate n.comps

mutual
def ty : HolType → List String
  | .mk _ (.var s) => ["v", s]
  | .mk _ (.op n _ args) => ["o", name n, toString args.length] ++ tys args
def tys : List HolType → List String
  | [] => []
  | t :: ts => ty t ++ tys ts
end

def term : Term → List String
  | .mk _ (.bvar i t) => ["b", toString i] ++ ty t
  | .mk _ (.const n _ t) => ["c", name n] ++ ty t
  | .mk _ (.fvar n t) => ["f", name n] ++ ty t
  | .mk _ (.app f x _) => "@" :: term f ++ term x
  | .mk _ (.abs t b _) => "\\" :: ty t ++ term b

def declLine (ci : ConstInfo) : List String :=
  match ci.kind with
  | .defn v => ["decl", toString ci.name, "defn"] ++ expr ci.type ++ expr v
  | _ => ["decl", toString ci.name, "thm"] ++ expr ci.type

def opLine (o : OpDef × Expr) : List String :=
  ["op", name o.1.name, toString o.1.arity] ++ expr o.1.e ++ expr o.2

def vars (vs : List String) : String := if vs.isEmpty then "-" else ",".intercalate vs

def constLine (d : ConstDef) : List String :=
  ["const", name d.name] ++ expr d.e ++ [vars d.vs, vars d.ws] ++ ty d.gty

def lines : List (List String) :=
  baseEnv.consts.reverse.map declLine ++ HolBase.baseOps.map opLine ++ HolBase.base.consts.map constLine ++ HolBase.axioms.map fun a => "axiom" :: term a

/-- Everything printed is one of the forms above. -/
theorem lines_whole : lines.all (fun l => !l.contains "?") = true := by decide +kernel

def text : String := String.join (lines.map fun l => " ".intercalate l ++ "\n")

def emit (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  IO.FS.writeFile s!"{outDir}/hol_base.txt" text
  IO.println s!"HOLBASE {outDir}/hol_base.txt ({lines.length} lines)"

end PanZk.ZkHol.HolBaseEmit
