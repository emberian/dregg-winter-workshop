import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.OfList`: a list of templates as a balanced template

A piece whose rows are computed by ordinary Lean functions of a fixed shape
is a list of row templates. `ofList` puts it in `Many` with logarithmic
nesting, which the loader's decoder bounds, and `eval_ofList` says that it
denotes the list.
-/

namespace Dsig.Sheetpan.Gen

set_option autoImplicit false

variable {α β : Type}

/-- Join neighbours. -/
def pairUp : List (Many α) → List (Many α)
  | a :: b :: rest => .app a b :: pairUp rest
  | l => l

/-- Join neighbours `n` times, then what is left in a chain. -/
def joinAll : Nat → List (Many α) → Many α
  | _, [] => .nil
  | _, [x] => x
  | 0, a :: b :: rest => .app a (joinAll 0 (b :: rest))
  | n + 1, a :: b :: rest => joinAll n (pairUp (a :: b :: rest))

/-- The template of a list, nested to depth `12` for up to `4096` entries. -/
def ofList (xs : List α) : Many α := joinAll 12 (xs.map .one)

variable (inst : List Nat → List Nat → α → β) (ps env : List Nat)

theorem eval_pairUp : ∀ l : List (Many α),
    (pairUp l).flatMap (·.eval inst ps env) = l.flatMap (·.eval inst ps env)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by simp [pairUp, Many.eval, eval_pairUp rest, List.append_assoc]

theorem eval_joinAll : ∀ (n : Nat) (l : List (Many α)),
    (joinAll n l).eval inst ps env = l.flatMap (·.eval inst ps env)
  | n, [] => by cases n <;> simp [joinAll, Many.eval]
  | n, [x] => by cases n <;> simp [joinAll]
  | 0, a :: b :: rest => by simp [joinAll, Many.eval, eval_joinAll 0 (b :: rest)]
  | n + 1, a :: b :: rest => by rw [joinAll, eval_joinAll n, eval_pairUp]

/-- `ofList xs` denotes the instances of `xs`, in order. -/
theorem eval_ofList (xs : List α) : (ofList xs).eval inst ps env = xs.map (inst ps env) := by
  rw [ofList, eval_joinAll, List.flatMap_map]
  simp [Many.eval]

theorem mem_ofList {xs : List α} {x : α} (h : x ∈ xs) : inst ps env x ∈ (ofList xs).eval inst ps env := by
  rw [eval_ofList]; exact List.mem_map_of_mem h

end Dsig.Sheetpan.Gen
