import PanZk.ZkLean.ConvCert

/-!
# `PanZk.ZkLean.PtrCache`: object addresses for the untrusted certificate producers

A typed certificate is a small graph in memory and an exponentially large tree. The producers that
walk one (`LeanProver`, `SlabWitness`, `ProofCompiler.compileShared`) therefore remember the nodes
they have visited by address, and compare terms by address before they compare them by structure.
Lean has no safe way to read an address, so every `unsafe` and `implemented_by` they need is here.

What a theorem sees is the other side of each pair: `addr` is an opaque value about which nothing is
provable, and `exprEq`, `ctxEq` are equality. Only compiled code runs the versions with addresses.
What the producers write is checked afterwards by functions that use none of this.
-/

namespace PanZk.ZkLean.PtrCache

set_option autoImplicit false

private unsafe def addrU {α : Type} (a : α) : USize := ptrAddrUnsafe a

/-- The address of an object, as a table key. An address names one object while that object is
alive, so a table keyed by addresses keeps its objects. -/
@[implemented_by addrU] opaque addr {α : Type} (a : α) : USize

private unsafe def exprEqU (a b : Expr) : Bool :=
  if ptrEq a b then true else
  match a, b with
  | .app f x, .app g y | .lam f x, .lam g y | .forallE f x, .forallE g y => exprEqU f g && exprEqU x y
  | .letE A v x, .letE B w y => exprEqU A B && exprEqU v w && exprEqU x y
  | .proj s i x, .proj t j y => s == t && i == j && exprEqU x y
  | .bvar i, .bvar j | .fvar i, .fvar j => i == j
  | .sort u, .sort v => u == v
  | .const c us, .const d vs => c == d && us == vs
  | .lit l, .lit m => l == m
  | _, _ => false

/-- Equality of terms; compiled code stops at shared nodes. -/
@[implemented_by exprEqU] def exprEq (a b : Expr) : Bool := decide (a = b)

private unsafe def ctxEqU (Γ Δ : LCtx) : Bool :=
  if ptrEq Γ Δ then true else
  match Γ, Δ with
  | [], [] => true
  | .cdecl x A :: Γ, .cdecl y B :: Δ => x == y && exprEqU A B && ctxEqU Γ Δ
  | .ldecl x A v :: Γ, .ldecl y B w :: Δ => x == y && exprEqU A B && exprEqU v w && ctxEqU Γ Δ
  | _, _ => false

/-- Equality of contexts; compiled code stops at shared nodes. -/
@[implemented_by ctxEqU] def ctxEq (Γ Δ : LCtx) : Bool := decide (Γ = Δ)

end PanZk.ZkLean.PtrCache
