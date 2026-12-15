import PanZk.ZkLean.ClosureNbeAndPropErasure

/-!
Check a proposed instantiation of a dependent theorem. A matcher chooses
the arguments. Each argument still needs a typing certificate in the same
context, even if the body ignores it. The uninstantiated telescope is
traversed once. Only demanded domains and the final result are read back.

A block stops when its source no longer exposes a syntactic Π. Conversion
of a head or argument can use ordinary TyCert.conv. This is a conservative
extension of checkTy, as witnessed by the executable expansion below.
-/
namespace PanZk.ZkLean.SpineCert
open ClosureNbeAndPropErasure

set_option autoImplicit false

structure Block where
  head : TyCert
  args : List TyCert

variable (T : TCtx) (Γ : LCtx)

/-- Arguments in σ are in de Bruijn order, newest first. -/
def consume (f P : Expr) (σ : List Expr) : List TyCert → Option (Expr × Expr)
  | [] => some (f, psubst 0 σ P)
  | a :: rest =>
    match P, checkTy T Γ a with
    | .forallE A B, some (x, X) =>
      if X = psubst 0 σ A then consume (.app f x) B (x :: σ) rest else none
    | _, _ => none

def check (b : Block) : Option (Expr × Expr) := do
  let (f, P) ← checkTy T Γ b.head
  consume T Γ f P [] b.args

/-- The claimed type is supplied by the caller independently of the block. -/
def accepts (goal : Expr) (b : Block) : Bool :=
  match check T Γ b with
  | some (_, A) => decide (A = goal)
  | none => false

/-- Reference path for the original consumer. It explicitly materializes
every intermediate type. The fast checker never calls this function. -/
def expand (cert : TyCert) (P : Expr) (σ : List Expr) : List TyCert → Option TyCert
  | [] => some cert
  | a :: rest =>
    match P, checkTy T Γ a with
    | .forallE _A B, some (x, X) =>
      let c := TyCert.app cert (.refl (psubst 0 σ P)) a (.refl X)
      expand c B (x :: σ) rest
    | _, _ => none

def lower (b : Block) : Option TyCert := do
  let (_, P) ← checkTy T Γ b.head
  expand T Γ b.head P [] b.args

private theorem go (args : List TyCert) (c : TyCert) (f P : Expr) (σ : List Expr)
    (hc : checkTy T Γ c = some (f, psubst 0 σ P))
    (r : Expr × Expr) (ok : consume T Γ f P σ args = some r) :
    ∃ c', expand T Γ c P σ args = some c' ∧ checkTy T Γ c' = some r := by
  induction args generalizing c f P σ with
  | nil => rw [consume] at ok; exact ⟨c, by rw [expand], hc.trans ok⟩
  | cons a rest ih =>
    rw [consume.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i A B x X ha
      split at ok
      · rename_i dom
        let c' := TyCert.app c (.refl (psubst 0 σ (.forallE A B))) a (.refl X)
        have h : checkTy T Γ c' = some (.app f x, psubst 0 (x :: σ) B) := by
          simp [c', checkTy, hc, ha, checkConv, psubst, dom, Expr.inst1, instAt_psubst_succ]
        obtain ⟨d, hd, he⟩ := ih c' _ _ _ h ok
        exact ⟨d, by rw [expand.eq_def]; simp only [ha]; exact hd, he⟩
      · contradiction
    · contradiction

theorem expands (b : Block) (r : Expr × Expr) (ok : check T Γ b = some r) :
    ∃ c, lower T Γ b = some c ∧ checkTy T Γ c = some r := by
  cases h : checkTy T Γ b.head with
  | none => simp [check, h] at ok
  | some v =>
    obtain ⟨f,P⟩ := v
    have hc : checkTy T Γ b.head = some (f, psubst 0 [] P) := by rw [psubst_nil, h]
    simpa [lower, h] using go T Γ b.args b.head f P [] hc r (by simpa [check, h] using ok)

theorem sound (b : Block) (f A : Expr) (ok : check T Γ b = some (f, A)) :
    HasType T Γ f A := by
  obtain ⟨c, _, h⟩ := expands T Γ b _ ok
  exact checkTy_sound T Γ c f A h

theorem accepts_sound (goal : Expr) (b : Block) (ok : accepts T Γ goal b = true) :
    ∃ f, HasType T Γ f goal := by
  unfold accepts at ok
  split at ok
  · rename_i f A h
    exact ⟨f, (of_decide_eq_true ok : A = goal) ▸ sound T Γ b f A h⟩
  · contradiction

#assert_std_axioms expands
#assert_std_axioms accepts_sound

end PanZk.ZkLean.SpineCert
