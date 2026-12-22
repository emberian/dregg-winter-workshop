/-
# PanZk.ZkLean.TypedConvTeeth — the untyped derivation of `False` is refused

Over a proposition with two constructors, `inductive TwoProp : Prop | a | b`, an untyped conversion
judgment relates any two terms `x` and `y`:

1. `a ≡ b` by proof irrelevance;
2. `TwoProp.rec M x y a ≡ TwoProp.rec M x y b` by congruence;
3. the left side computes to `x` and the right side to `y`;
4. an untyped `conv` then moves `Prop : Type` to `Prop : False`, with `x = Type` and `y = False`.

Step 1 is right and stays (`irr_accepted`). `TwoProp.rec` eliminates into `Prop` only, so in step 2
with `M = Prop`, `x = Type`, `y = False` neither side has a type, and a typed equation needs one:

* `every_side_typed`: a term on either side of an accepted equation has the equation's type. This is
  the general statement; each refusal below is a consequence for one certificate.
* `spine_refused`: no typing certificate for the recursor applied to an argument whose type is not,
  letter for letter, the motive's type `TwoProp → Prop`. Moving the argument there takes an equation
  `Type ≡ TwoProp → Prop`, and `motive_conversion_refused` runs the conversion search for it.
* `bridge_refused`, `false_refused`, `false_decl_refused`: the four steps with the congruence taken
  at reflexivity of the applied recursor, at the recursor's own type, and through the elaborator, by
  `checkConv`, `checkTy` and `checkDecl`.
* `typed_bridge_accepted`, `typed_bridgeAt_accepted`: the same certificate with a motive
  `TwoProp → Prop` is accepted. The conclusion relates two proofs of one proposition.

That no derivation whatever proves `False` over `Teeth.E` needs a model, and is
`PanZk.ZkLean.KernelConsistency`: with no hypothesis for derivations that type only the sorts below
three, and with set models of every finite height for all of them.
-/
import PanZk.ZkLean.Teeth
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.TypedConvTeeth

open PanZk.ZkLean PanZk.ZkLean.Teeth

set_option autoImplicit false

attribute [local irreducible] E

abbrev T : TCtx := ⟨E, []⟩

def two : Expr := .const 40 []
def recC : TyCert := .const 43 []
def falseE : Expr := .const 20 []

/-- `TwoProp.a ≡ TwoProp.b : TwoProp`. -/
def irr : ConvCert := .proofIrrel (.const 41 []) (.const 42 []) (.const 40 [])

theorem irr_accepted : checkConv T [] irr = some (.const 41 [], .const 42 [], two) := by decide +kernel

/-! ## The general statement -/

/-- Both sides of a derivable equation have its type. -/
theorem every_side_typed (S : TCtx) (Γ : LCtx) (c : ConvCert) (a b A : Expr)
    (h : checkConv S Γ c = some (a, b, A)) : HasType S Γ a A ∧ HasType S Γ b A :=
  let d := checkConv_sound S Γ c a b A h
  ⟨d.left, d.right⟩

/-- A congruence of applications is accepted only with the function side at a `Π` whose domain is
the argument side's type. -/
theorem congApp_needs_pi (S : TCtx) (Γ : LCtx) (c₁ c₂ : ConvCert) (a b A : Expr)
    (h : checkConv S Γ (.congApp c₁ c₂) = some (a, b, A)) :
    ∃ f f' x x' D B, checkConv S Γ c₁ = some (f, f', .forallE D B) ∧
      checkConv S Γ c₂ = some (x, x', D) ∧ a = .app f x ∧ b = .app f' x' := by
  simp only [checkConv, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨f, f', F, h₁, x, x', X, h₂, h⟩ := h
  split at h
  · rename_i D B
    split at h
    · rename_i hX
      simp only [Option.some.injEq, Prod.mk.injEq] at h hX
      subst hX
      exact ⟨f, f', x, x', _, B, h₁, h₂, h.1.symm, h.2.1.symm⟩
    · contradiction
  · contradiction

/-- The target of a conversion is a type. -/
theorem conv_target_sorted (S : TCtx) (Γ : LCtx) (c : TyCert) (cc : ConvCert) (e B : Expr)
    (h : checkTy S Γ (.conv c cc) = some (e, B)) : ∃ u, HasType S Γ B (.sort u) := by
  simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨p, P, _, q, r, R, h₂, h⟩ := h
  split at h
  · rename_i u
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, (checkConv_sound S Γ cc _ _ _ h₂).right⟩
    · contradiction
  · contradiction

/-! ## The recursor's motive -/

/-- The type of a motive for `TwoProp.rec`. -/
def motiveTy : Expr := .forallE two propS

theorem recC_type : (checkTy T [] recC).map (fun p => match p.2 with
    | .forallE A _ => A
    | _ => .bvar 0) = some motiveTy := by decide +kernel

/-- `TwoProp.rec` applied, with the recursor cited from the environment, to an argument whose
certificate concludes at another type than `TwoProp → Prop`: refused. -/
theorem spine_refused (ca : TyCert) (e A : Expr) (ha : checkTy T [] ca = some (e, A))
    (hA : A ≠ motiveTy) : checkTy T [] (.app recC ca) = none := by
  have hr := recC_type
  cases hc : checkTy T [] recC with
  | none => rw [hc] at hr; contradiction
  | some p =>
    obtain ⟨r, R⟩ := p
    rw [hc] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    simp only [checkTy.eq_4, hc, ha, Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i D B _
      simp only at hr
      rw [hr, ite_eq_right_iff]
      intro h; exact absurd h hA
    · rfl

/-- `Prop : Type`, so `Prop` as a motive is refused. -/
theorem prop_motive_refused : checkTy T [] (.app recC (.sort .zero)) = none :=
  spine_refused _ propS typeS (by decide +kernel) (by decide +kernel)

/-- The conversion search finds no equation between `Type` and `TwoProp → Prop`. -/
theorem motive_conversion_refused : Prover.defeqC E fuel [] typeS motiveTy = none := by decide +kernel

/-! ## The four steps -/

/-- `TwoProp.rec M x y` with its arguments cited at their own types. -/
def headCert (M x y : TyCert) : TyCert := .app (.app (.app recC M) x) y

/-- `TwoProp.rec Prop Type False`. -/
def badHead : TyCert := headCert (.sort .zero) (.sort (.succ .zero)) (.const 20 [])

theorem badHead_refused : checkTy T [] badHead = none := by decide +kernel

/-- One side of step 3, as search writes it: `ι`, then `β` for each argument. -/
def side (k : Nat) (M x y : Expr) : Prover.Skel × Expr :=
  Prover.whnfC E [] fuel (Expr.mkApps (.const 43 []) [M, x, y, .const k []])

/-- Search does compute the two sides to `x` and `y`: what is refused is the typing. -/
theorem sides_compute : (side 41 propS typeS falseE).2 = typeS ∧ (side 42 propS typeS falseE).2 = falseE := by
  decide +kernel

/-- The elaborator over a skeleton, from no typings. -/
def elaborate (s : Prover.Skel) : Option Prover.EqJ :=
  (Prover.elabT Prover.listMemo T (Prover.searchC E false fuel) (Prover.elabFuel fuel) [] s).run' []

/-- Neither computation has a typed certificate the elaborator can write. -/
theorem sides_refused : (elaborate (side 41 propS typeS falseE).1).isNone = true ∧
    (elaborate (side 42 propS typeS falseE).1).isNone = true := by decide +kernel

/-- Steps 2 and 3 for the arguments `pre`, with the congruence at the given equation of the applied
recursor; the redexes take their typings from the congruence. -/
def bridgeAt (pre : List Expr) (head : ConvCert) : ConvCert :=
  let mid := ConvCert.congApp head irr
  .trans (.symm (.iota 43 [] pre 41 [] [] [] (.ofDefEq (.symm mid))))
    (.trans mid (.iota 43 [] pre 42 [] [] [] (.ofDefEq mid)))

def bridge (head : ConvCert) : ConvCert := bridgeAt [propS, typeS, falseE] head

/-- Every way to supply the congruence's function side listed here is refused: reflexivity of the
applied recursor, reflexivity of the bare recursor, and an equation of propositions or of proofs
standing in for it. -/
def heads : List ConvCert :=
  [.refl badHead, .refl recC, .refl (.sort .zero), .refl (.const 20 []), irr, .symm irr,
   .etaLam recC, .refl (.app recC (.sort .zero))]

theorem bridge_refused : ∀ h ∈ heads, checkConv T [] (bridge h) = none := by decide +kernel

/-- Step 4: `Prop : Type` moved to `False`. -/
def falseCert (head : ConvCert) : TyCert := .conv (.sort .zero) (bridge head)

theorem false_refused : ∀ h ∈ heads, checkTy T [] (falseCert h) = none := by decide +kernel

/-- `False` as a declared theorem, by the derivation: refused by the declaration checker, for every
value certificate built on `heads`. -/
theorem false_decl_refused : ∀ h ∈ heads,
    checkDecl E (.thm 99 [] falseE propS) (.val ⟨.const 20 [], falseCert h⟩) = none := by
  decide +kernel

/-- The proof term of step 4 types only at `Type`; `False` is not reached by search either. -/
theorem false_not_proved : Prover.proveL E [] false fuel [] propS falseE = none := by decide +kernel

/-! ## The same rules, typed -/

/-- `fun _ : TwoProp => False → False`. -/
def goodMotive : Expr := .lam two (.forallE falseE falseE)
/-- `fun h : False => h`. -/
def goodProof : Expr := .lam falseE (.bvar 0)

def goodSpine (k : Nat) : Expr := Expr.mkApps (.const 43 []) [goodMotive, goodProof, goodProof, .const k []]

/-- With a motive into `Prop`, both computations have typed certificates that the checker accepts,
and end in the chosen minor premise. -/
theorem typed_sides_accepted : ∀ k ∈ [41, 42],
    ((Prover.equate E [] fuel [] (goodSpine k) goodProof).bind (checkConv T [])).map
      (fun p => (p.1, p.2.1)) = some (goodSpine k, goodProof) := by decide +kernel

/-- The congruence over proof irrelevance is accepted too, at the motive's value. -/
theorem typed_bridge_accepted :
    ((Prover.infer E [] fuel [] (Expr.mkApps (.const 43 []) [goodMotive, goodProof, goodProof])).bind
      (fun c => checkConv T [] (.congApp (.refl c) irr))).map (fun p => (p.1, p.2.1)) =
      some (goodSpine 41, goodSpine 42) := by decide +kernel

/-- `bridgeAt` itself is accepted there, so what `bridge_refused` rejects is the typing of
`TwoProp.rec Prop Type False` and not the shape of the certificate. -/
theorem typed_bridgeAt_accepted :
    ((Prover.infer E [] fuel [] (Expr.mkApps (.const 43 []) [goodMotive, goodProof, goodProof])).bind
      (fun c => checkConv T [] (bridgeAt [goodMotive, goodProof, goodProof] (.refl c)))).isSome = true := by
  decide +kernel

#assert_std_axioms every_side_typed
#assert_std_axioms spine_refused
#assert_std_axioms bridge_refused
#assert_std_axioms false_refused
#assert_std_axioms false_decl_refused
#assert_std_axioms typed_bridge_accepted

end PanZk.ZkLean.TypedConvTeeth
