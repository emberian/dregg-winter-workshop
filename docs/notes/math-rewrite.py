"""Emit an isolated Lean benchmark. See math-rewrite.md for invocation and units."""
from itertools import product

print(r"""
import Lean
open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
-- Count structurally distinct expression nodes, charging each curried app.
partial def visit (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
  if seen.contains e then seen else
    let s := seen.insert e
    match e with
    | .app f a => visit a (visit f s)
    | .lam _ t b _ | .forallE _ t b _ => visit b (visit t s)
    | .letE _ t v b _ => visit b (visit v (visit t s))
    | .mdata _ b | .proj _ _ b => visit b s
    | _ => s

-- Strip the shared telescope, keeping de Bruijn indices aligned at the root.
partial def countBody (ty pf : Expr) : Nat × Nat :=
  match ty, pf with
  | .forallE _ _ t _, .lam _ _ p _ => countBody t p
  | _, _ =>
    let goal := visit ty {}
    (goal.size, (visit pf goal).size - goal.size)

def report (n : Name) (rows : Nat) : CoreM Unit := do
  let .thmInfo th ← getConstInfo n | throwError "not theorem"
  let (g, p) := countBody th.type th.value
  logInfo m!"{n} goal={g} extra={p} pairs={rows}"

-- One admissible inference, proved once per schematic homomorphism law.
theorem pushOp {A B : Type} {m : A → A → A} {n : B → B → B} {f : A → B}
    (h : ∀ a b, f (m a b) = n (f a) (f b))
    {a b : A} {c d : B} (l : f a = c) (r : f b = d) :
    f (m a b) = n c d := by rw [h, l, r]
#print axioms pushOp

-- Fixed-language cut. A tree in target position means the same variables
-- mapped by f at the leaves and combined with n at forks.
inductive Tree where
  | var (i : Nat)
  | fork (x y : Tree)
open Tree

def denote {A : Type} (m : A → A → A) (v : Nat → A) : Tree → A
  | var i => v i
  | fork x y => m (denote m v x) (denote m v y)

-- Return a work counter for the accepting traversal. No proof search.
def check : Tree → Tree → Option Nat
  | var i, var j => if i = j then some 0 else none
  | fork x y, fork z w => do
    let a ← check x z
    let b ← check y w
    return a + b + 1
  | _, _ => none

theorem check_sound {A B : Type} (m : A → A → A) (n : B → B → B)
    (f : A → B) (h : ∀ a b, f (m a b) = n (f a) (f b)) (v : Nat → A)
    (s t : Tree) (k : Nat) (ok : check s t = some k) :
    f (denote m v s) = denote n (f ∘ v) t := by
  induction s generalizing t k with
  | var i =>
    cases t with
    | var j =>
      by_cases e : i = j
      · subst j; rfl
      · simp [check, e] at ok
    | fork => simp [check] at ok
  | fork x y lx ly =>
    cases t with
    | var => simp [check] at ok
    | fork z w =>
      cases a : check x z with
      | none => simp [check, a] at ok
      | some i =>
        cases b : check y w with
        | none => simp [check, a, b] at ok
        | some j => exact pushOp h (lx z i a) (ly w j b)
#print axioms check_sound
example : check (fork (var 1) (var 2)) (fork (var 2) (var 1)) = none := by decide
example : check (fork (var 1) (var 2)) (var 1) = none := by decide
""")

def tree(xs, balanced):
    if len(xs) == 1:
        return xs[0]
    k = len(xs) // 2 if balanced else len(xs) - 1
    return tree(xs[:k], balanced), tree(xs[k:], balanced)

def render(t, side):
    if isinstance(t, str):
        if side == "tree":
            return f"(var {t[1:]})"
        return {"src":t, "dst":f"(f {t})", "pf":f"(Eq.refl (f {t}))"}[side]
    op = {"src":"m", "dst":"n", "pf":"pushOp h", "tree":"fork"}[side]
    return f"({op} {render(t[0], side)} {render(t[1], side)})"

for size, balanced in product((4, 8, 16, 32, 64, 128), (False, True)):
    xs = [f"x{i}" for i in range(size)]
    t = tree(xs, balanced)
    goal = f"f {render(t,'src')} = {render(t,'dst')}"
    tr = render(t, "tree")
    print(f"example : check {tr} {tr} = some {size - 1} := by decide")
    valuation = "(fun i => [" + ", ".join(xs) + "][i]?.getD x0)"
    for method, proof in [
        ("rw", "by rw [" + ", ".join(["h"] * (size-1)) + "]"),
        ("simp", "by simp only [h]"),
        ("fused", render(t, "pf")),
        ("cut", f"check_sound m n f h {valuation} {tr} {tr} {size - 1} rfl"),
    ]:
        name = f"{method}_{'bal' if balanced else 'comb'}_{size}"
        print(f"""theorem {name} (A B : Type) (m : A → A → A) (n : B → B → B)
    (f : A → B) (h : ∀ a b, f (m a b) = n (f a) (f b))
    ({" ".join(xs)} : A) : {goal} := {proof}
run_meta report ``{name} {size-1}
""")
