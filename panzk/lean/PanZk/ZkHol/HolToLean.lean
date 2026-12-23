import PanZk.ZkLean.ConvCert
import PanZk.HolMeta.Deriv
import Dsig.Tactics.StdAxioms

/-!
# HOL derivations as proof terms of the Lean kernel

`trTy` and `trTm` translate HOL types and terms to expressions of `PanZk.ZkLean`: `bool` is `Prop`,
`a → b` is a `Π`, a type is a `Type`, primitive equality is `Eq`. What a type variable, a type operator,
a constant or a free variable stands for is given by a valuation `Val`, whose entries are arbitrary
expressions; `Val.Ok` says that each is closed and has the translated type. A valuation plays the part
that `HolMeta.Model` plays for `deriv_sound`, and the proof has the same shape: `instTy`, `instTm` and
`absThm` move to another valuation.

* `trTm_hasType`: a well-typed HOL term translates to a well-typed expression.
* `deriv_to_lean`: if `Deriv axs hs c`, every valuation of a class that satisfies the axioms and inhabits the
  hypotheses inhabits the conclusion: there is a term `p` with `HasType T Γ p (trTm c)`.
* `deriv_to_lean_seq`: the same as one closed statement, `h₁ → … → hₙ → c`.

The ten rules need five facts about `Eq` (`Kit`): reflexivity, transport along an equation of propositions,
congruence of application, function extensionality and propositional extensionality. `Kit.Ok` asks for
closed terms of those types in the environment, and `constKit_ok` reads them off constants. In Lean the last
two follow from `Quot.sound` and `propext`, the others from no axiom.

Valuations exist: `Carriers` builds one from inhabited carriers, `Carriers.props` in any environment. So
`pure_hol_in_lean` has no hypothesis but the derivation.
-/

namespace PanZk.ZkHol.HolToLean

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkLean

set_option autoImplicit false

/-! ## The facts about equality -/

/-- `Prop`. -/
abbrev propE : Expr := .sort .zero
/-- `Type`. -/
abbrev typeE : Expr := .sort (.succ .zero)

/-- `Eq` at `Type`, and the five facts. -/
structure Kit where
  eq : Expr
  refl : Expr
  mp : Expr
  congr : Expr
  ext : Expr
  pext : Expr

namespace Kit

/-- `@Eq A a b`. -/
def mkEq (K : Kit) (A a b : Expr) : Expr := .app (.app (.app K.eq A) a) b

/-- `Π (α : Type), α → α → Prop`. -/
def eqTy : Expr := .forallE typeE (.forallE (.bvar 0) (.forallE (.bvar 1) propE))

/-- `Π (α : Type) (a : α), a = a`. -/
def reflTy (K : Kit) : Expr := .forallE typeE (.forallE (.bvar 0) (K.mkEq (.bvar 1) (.bvar 0) (.bvar 0)))

/-- `Π (P Q : Prop), P = Q → P → Q`. -/
def mpTy (K : Kit) : Expr :=
  .forallE propE (.forallE propE (.forallE (K.mkEq propE (.bvar 1) (.bvar 0)) (.forallE (.bvar 2) (.bvar 2))))

/-- `Π (α β : Type) (f g : α → β) (x y : α), f = g → x = y → f x = g y`. -/
def congrTy (K : Kit) : Expr :=
  .forallE typeE <| .forallE typeE <|
  .forallE (.forallE (.bvar 1) (.bvar 1)) <| .forallE (.forallE (.bvar 2) (.bvar 2)) <|
  .forallE (.bvar 3) <| .forallE (.bvar 4) <|
  .forallE (K.mkEq (.forallE (.bvar 5) (.bvar 5)) (.bvar 3) (.bvar 2)) <|
  .forallE (K.mkEq (.bvar 6) (.bvar 2) (.bvar 1)) <|
  K.mkEq (.bvar 6) (.app (.bvar 5) (.bvar 3)) (.app (.bvar 4) (.bvar 2))

/-- `Π (α β : Type) (f g : α → β), (∀ x, f x = g x) → f = g`. -/
def extTy (K : Kit) : Expr :=
  .forallE typeE <| .forallE typeE <|
  .forallE (.forallE (.bvar 1) (.bvar 1)) <| .forallE (.forallE (.bvar 2) (.bvar 2)) <|
  .forallE (.forallE (.bvar 3) (K.mkEq (.bvar 3) (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0)))) <|
  K.mkEq (.forallE (.bvar 4) (.bvar 4)) (.bvar 2) (.bvar 1)

/-- `Π (P Q : Prop), (P → Q) → (Q → P) → P = Q`. -/
def pextTy (K : Kit) : Expr :=
  .forallE propE <| .forallE propE <|
  .forallE (.forallE (.bvar 1) (.bvar 1)) <| .forallE (.forallE (.bvar 1) (.bvar 3)) <|
  K.mkEq propE (.bvar 3) (.bvar 2)

/-- The facts are proved in `T`, in every local context. -/
structure Ok (K : Kit) (T : TCtx) : Prop where
  range : K.eq.bvarRange = 0
  fvars : ∀ x, K.eq.hasFVarId x = false
  eq : ∀ Γ, HasType T Γ K.eq eqTy
  refl : ∀ Γ, HasType T Γ K.refl K.reflTy
  mp : ∀ Γ, HasType T Γ K.mp K.mpTy
  congr : ∀ Γ, HasType T Γ K.congr K.congrTy
  ext : ∀ Γ, HasType T Γ K.ext K.extTy
  pext : ∀ Γ, HasType T Γ K.pext K.pextTy

end Kit

/-! ## Valuations and the translation -/

/-- What the names of a HOL signature stand for. -/
structure Val where
  tv : String → Expr
  op : OTName → TyProv → Nat → Expr
  cn : OTName → CProv → HolType → Expr
  fv : OTName → HolType → Expr

/-- A type operator applied to translated arguments. -/
def tyNode (V : Val) (name : OTName) (prov : TyProv) (as : List Expr) : Expr :=
  match prov, as with
  | .undef, [] => if name = boolName then propE else V.op name .undef 0
  | .undef, [a, b] => if name = arrowName then .forallE a b else .app (.app (V.op name .undef 2) a) b
  | p, as => as.foldl Expr.app (V.op name p as.length)

mutual
def trTy (V : Val) : HolType → Expr
  | .mk _ (.var s) => V.tv s
  | .mk _ (.op name prov args) => tyNode V name prov (trTyList V args)
def trTyList (V : Val) : List HolType → List Expr
  | [] => []
  | t :: ts => trTy V t :: trTyList V ts
end

/-- `α` when the type is `α → α → bool`. -/
def eqDom? : HolType → Option HolType
  | .mk _ (.op n .undef [α, .mk _ (.op m .undef [β, .mk _ (.op b .undef [])])]) =>
    if n = arrowName ∧ m = arrowName ∧ b = boolName ∧ β = α then some α else none
  | _ => none

/-- `α` when the constant is primitive equality at `α`. -/
def eqHead? (n : OTName) (p : CProv) (ty : HolType) : Option HolType :=
  match p with
  | .undef => if n = eqName then eqDom? ty else none
  | _ => none

def trConst (K : Kit) (V : Val) (n : OTName) (p : CProv) (ty : HolType) : Expr :=
  match eqHead? n p ty with
  | some α => .app K.eq (trTy V α)
  | none => V.cn n p ty

/-- The translation of a term under `d` binders of its own, with `ρ` for the indices above them. -/
def trTm (K : Kit) (V : Val) (ρ : List Expr) : Nat → Term → Expr
  | d, .mk _ (.bvar i _) => if i < d then .bvar i else ρ.getD (i - d) propE
  | _, .mk _ (.fvar n ty) => V.fv n ty
  | _, .mk _ (.const n p ty) => trConst K V n p ty
  | d, .mk _ (.app f a _) => .app (trTm K V ρ d f) (trTm K V ρ d a)
  | d, .mk _ (.abs bty body _) => .lam (trTy V bty) (trTm K V ρ (d + 1) body)

/-- A sequent of closed terms as one proposition, `h₁ → … → hₙ → c`. -/
def trSeq (K : Kit) (V : Val) : List Term → Term → Expr
  | [], c => trTm K V [] 0 c
  | h :: hs, c => .forallE (trTm K V [] 0 h) (trSeq K V hs c)

/-! ## Closed expressions -/

/-- No loose index, and no free variable numbered `b` or more. -/
def Clean (b : Nat) (e : Expr) : Prop := e.bvarRange = 0 ∧ ∀ x, b ≤ x → e.hasFVarId x = false

theorem Clean.mono {b b' : Nat} {e : Expr} (h : Clean b e) (hb : b ≤ b') : Clean b' e :=
  ⟨h.1, fun x hx => h.2 x (Nat.le_trans hb hx)⟩

theorem Clean.inst {b : Nat} {e : Expr} (h : Clean b e) (c : Nat) (v : Expr) : Expr.instAt c v e = e :=
  Expr.instAt_of_range_le e c v (by rw [h.1]; exact Nat.zero_le _)

theorem Clean.lift {b : Nat} {e : Expr} (h : Clean b e) (c d : Nat) : Expr.liftLoose c d e = e :=
  Expr.liftLoose_of_range_le e c d (by rw [h.1]; exact Nat.zero_le _)

theorem Clean.abst {b : Nat} {e : Expr} (h : Clean b e) {x : Nat} (hx : b ≤ x) (c : Nat) :
    Expr.abstractAt x c e = e :=
  Expr.abstractAt_of_not_hasFVarId e x c (h.2 x hx)

theorem clean_prop (b : Nat) : Clean b propE := ⟨rfl, fun _ _ => rfl⟩

theorem clean_fvar {b x : Nat} (h : x < b) : Clean b (.fvar x) :=
  ⟨rfl, fun y hy => by simp only [Expr.hasFVarId, beq_eq_false_iff_ne]; omega⟩

theorem clean_app {b : Nat} {f a : Expr} (hf : Clean b f) (ha : Clean b a) : Clean b (.app f a) :=
  ⟨by simp [Expr.bvarRange, hf.1, ha.1], fun x hx => by simp [Expr.hasFVarId, hf.2 x hx, ha.2 x hx]⟩

theorem clean_pi {b : Nat} {f a : Expr} (hf : Clean b f) (ha : Clean b a) : Clean b (.forallE f a) :=
  ⟨by simp [Expr.bvarRange, hf.1, ha.1], fun x hx => by simp [Expr.hasFVarId, hf.2 x hx, ha.2 x hx]⟩

theorem clean_foldl {b : Nat} : (as : List Expr) → (f : Expr) → Clean b f → (∀ a ∈ as, Clean b a) →
    Clean b (as.foldl Expr.app f)
  | [], _, hf, _ => hf
  | a :: as, _, hf, h => clean_foldl as _ (clean_app hf (h a List.mem_cons_self))
      fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem inst_abstract (x : Nat) : (e : Expr) → (c : Nat) → e.bvarRange ≤ c →
    Expr.instAt c (.fvar x) (Expr.abstractAt x c e) = e
  | .bvar i, c, h => by
    simp only [Expr.bvarRange] at h
    simp only [Expr.abstractAt, Expr.instAt, ite_eq_left (show i < c by omega)]
  | .fvar y, c, _ => by
    by_cases h : y = x
    · simp [Expr.abstractAt, h, Expr.instAt, Expr.liftLoose]
    · simp [Expr.abstractAt, h, Expr.instAt]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp only [Expr.abstractAt, Expr.instAt, inst_abstract x f c h.1, inst_abstract x a c h.2]
  | .lam t b, c, h | .forallE t b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp only [Expr.abstractAt, Expr.instAt, inst_abstract x t c h.1, inst_abstract x b (c + 1) (by omega)]
  | .letE t v b, c, h => by
    simp only [Expr.bvarRange, Nat.max_le] at h
    simp only [Expr.abstractAt, Expr.instAt, inst_abstract x t c h.1.1, inst_abstract x v c h.1.2,
      inst_abstract x b (c + 1) (by omega)]
  | .proj s i e, c, h => by
    simp only [Expr.bvarRange] at h
    simp only [Expr.abstractAt, Expr.instAt, inst_abstract x e c h]

/-! ## Local contexts -/

/-- Every variable of `Γ` has the same declaration in `Γ'`. -/
def Ext (Γ Γ' : LCtx) : Prop := ∀ x d, Γ.find? x = some d → Γ'.find? x = some d

theorem Ext.rfl' (Γ : LCtx) : Ext Γ Γ := fun _ _ h => h

theorem Ext.trans {Γ₁ Γ₂ Γ₃ : LCtx} (h : Ext Γ₁ Γ₂) (h' : Ext Γ₂ Γ₃) : Ext Γ₁ Γ₃ :=
  fun x d hd => h' x d (h x d hd)

theorem Ext.push {Γ : LCtx} {x : Nat} (hx : Γ.fresh x = true) (A : Expr) : Ext Γ (.cdecl x A :: Γ) := by
  intro y d hd
  have hne : x ≠ y := by
    rintro rfl
    unfold LCtx.find? at hd
    have hm := List.mem_of_find?_eq_some hd
    have hp := List.find?_some hd
    have := List.all_eq_true.mp hx d hm
    simp only [beq_iff_eq] at hp
    simp [hp] at this
  unfold LCtx.find? at hd ⊢
  rw [List.find?_cons_of_neg (by simpa [LDecl.id] using hne)]
  exact hd

theorem find_push (Γ : LCtx) (x : Nat) (A : Expr) :
    LCtx.find? (.cdecl x A :: Γ) x = some (.cdecl x A) := by simp [LCtx.find?, LDecl.id]

theorem exists_fresh (Γ : LCtx) (b : Nat) : ∃ x, b ≤ x ∧ Γ.fresh x = true := by
  have : ∀ Γ : LCtx, ∃ m, ∀ x, m ≤ x → Γ.fresh x = true := by
    intro Γ
    induction Γ with
    | nil => exact ⟨0, fun _ _ => rfl⟩
    | cons d Γ ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨max m (d.id + 1), fun x hx => ?_⟩
      have h1 := hm x (by omega)
      unfold LCtx.fresh at h1 ⊢
      rw [List.all_cons, h1, Bool.and_true, bne_iff_ne]
      omega
  obtain ⟨m, hm⟩ := this Γ
  exact ⟨max b m, by omega, hm _ (by omega)⟩

/-! ## Valuations that respect types -/

/-- `Type → … → Type`, with `n` arguments. -/
def tyOpKind : Nat → Expr
  | 0 => typeE
  | n + 1 => .forallE typeE (tyOpKind n)

/-- The type variables and type operators of `V` are closed, mention no variable numbered `b` or more, and
have their kinds in `Γ` and every extension. -/
structure Val.TyOk (V : Val) (T : TCtx) (b : Nat) (Γ : LCtx) : Prop where
  tvC : ∀ s, Clean b (V.tv s)
  opC : ∀ n p k, Clean b (V.op n p k)
  tvT : ∀ s Γ', Ext Γ Γ' → HasType T Γ' (V.tv s) typeE
  opT : ∀ n p k Γ', Ext Γ Γ' → HasType T Γ' (V.op n p k) (tyOpKind k)

/-- The same for every entry of `V`. -/
structure Val.Ok (V : Val) (T : TCtx) (b : Nat) (Γ : LCtx) : Prop extends V.TyOk T b Γ where
  cnC : ∀ n p ty, Clean b (V.cn n p ty)
  fvC : ∀ n ty, Clean b (V.fv n ty)
  cnT : ∀ n p ty Γ', Ext Γ Γ' → HasType T Γ' (V.cn n p ty) (trTy V ty)
  fvT : ∀ n ty Γ', Ext Γ Γ' → HasType T Γ' (V.fv n ty) (trTy V ty)

theorem Val.TyOk.mono {V : Val} {T : TCtx} {b : Nat} {Γ Γ' : LCtx} (h : V.TyOk T b Γ) (hΓ : Ext Γ Γ') :
    V.TyOk T b Γ' :=
  ⟨h.tvC, h.opC, fun s Γ₂ h₂ => h.tvT s Γ₂ (hΓ.trans h₂), fun n p k Γ₂ h₂ => h.opT n p k Γ₂ (hΓ.trans h₂)⟩

theorem Val.Ok.mono {V : Val} {T : TCtx} {b b' : Nat} {Γ Γ' : LCtx} (h : V.Ok T b Γ) (hb : b ≤ b')
    (hΓ : Ext Γ Γ') : V.Ok T b' Γ' where
  tvC s := (h.tvC s).mono hb
  opC n p k := (h.opC n p k).mono hb
  cnC n p ty := (h.cnC n p ty).mono hb
  fvC n ty := (h.fvC n ty).mono hb
  tvT s Γ₂ h₂ := h.tvT s Γ₂ (hΓ.trans h₂)
  opT n p k Γ₂ h₂ := h.opT n p k Γ₂ (hΓ.trans h₂)
  cnT n p ty Γ₂ h₂ := h.cnT n p ty Γ₂ (hΓ.trans h₂)
  fvT n ty Γ₂ h₂ := h.fvT n ty Γ₂ (hΓ.trans h₂)

/-! ## Types -/

theorem clean_tyNode {V : Val} {b : Nat} (hop : ∀ n p k, Clean b (V.op n p k)) (name : OTName) (prov : TyProv)
    (as : List Expr) (h : ∀ a ∈ as, Clean b a) : Clean b (tyNode V name prov as) := by
  unfold tyNode
  split
  · split
    · exact clean_prop b
    · exact hop _ _ _
  · have ha := h _ List.mem_cons_self
    have hb := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    split
    · exact clean_pi ha hb
    · exact clean_app (clean_app (hop _ _ _) ha) hb
  · exact clean_foldl _ _ (hop _ _ _) h

mutual
theorem clean_trTy {V : Val} {b : Nat} (htv : ∀ s, Clean b (V.tv s)) (hop : ∀ n p k, Clean b (V.op n p k)) :
    (t : HolType) → Clean b (trTy V t)
  | .mk _ (.var s) => by simpa only [trTy] using htv s
  | .mk _ (.op name prov args) => by
    simpa only [trTy] using clean_tyNode hop name prov _ (clean_trTyList htv hop args)
theorem clean_trTyList {V : Val} {b : Nat} (htv : ∀ s, Clean b (V.tv s)) (hop : ∀ n p k, Clean b (V.op n p k)) :
    (ts : List HolType) → ∀ a ∈ trTyList V ts, Clean b a
  | [], _, h => by simp [trTyList] at h
  | t :: ts, a, h => by
    simp only [trTyList, List.mem_cons] at h
    rcases h with rfl | h
    · exact clean_trTy htv hop t
    · exact clean_trTyList htv hop ts a h
end

theorem Val.Ok.tyC {V : Val} {T : TCtx} {b : Nat} {Γ : LCtx} (h : V.Ok T b Γ) (t : HolType) :
    Clean b (trTy V t) := clean_trTy h.tvC h.opC t

private theorem range_tyOpKind : ∀ n, (tyOpKind n).bvarRange = 0
  | 0 => rfl
  | n + 1 => by simp [tyOpKind, Expr.bvarRange, range_tyOpKind n]

private theorem foldl_hasType {T : TCtx} {Γ : LCtx} : (as : List Expr) → (f : Expr) →
    HasType T Γ f (tyOpKind as.length) → (∀ a ∈ as, HasType T Γ a typeE) →
    HasType T Γ (as.foldl Expr.app f) typeE
  | [], _, hf, _ => hf
  | a :: as, f, hf, h => by
    have h1 := HasType.app hf (h a List.mem_cons_self)
    rw [Expr.inst1, Expr.instAt_of_range_le _ 0 a (by rw [range_tyOpKind]; exact Nat.le_refl 0)] at h1
    exact foldl_hasType as _ h1 fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `A → B : Type` when `A B : Type` and `B` is closed. -/
theorem pi_hasType {T : TCtx} {Γ : LCtx} {b : Nat} {A B : Expr} (hA : HasType T Γ A typeE) (hBc : Clean b B)
    (hB : ∀ Γ', Ext Γ Γ' → HasType T Γ' B typeE) : HasType T Γ (.forallE A B) typeE := by
  obtain ⟨x, hx, hf⟩ := exists_fresh Γ b
  have h := HasType.forallE hf hA (hB _ (Ext.push hf A))
  rw [hBc.abst hx] at h
  exact .conv h (.sortEq (by decide) (by rfl) (.sort (by rfl)))

/-- `P → Q : Prop` when `P Q : Prop` and `Q` is closed. -/
theorem imp_hasType {T : TCtx} {Γ : LCtx} {b : Nat} {P Q : Expr} (hP : HasType T Γ P propE) (hQc : Clean b Q)
    (hQ : ∀ Γ', Ext Γ Γ' → HasType T Γ' Q propE) : HasType T Γ (.forallE P Q) propE := by
  obtain ⟨x, hx, hf⟩ := exists_fresh Γ b
  have h := HasType.forallE hf hP (hQ _ (Ext.push hf P))
  rw [hQc.abst hx] at h
  exact .conv h (.sortEq (by decide) (by rfl) (.sort (by rfl)))

theorem tyNode_hasType {V : Val} {T : TCtx} {b : Nat} {Γ : LCtx} (hV : V.TyOk T b Γ) (name : OTName)
    (prov : TyProv) (as : List Expr) (hc : ∀ a ∈ as, Clean b a)
    (h : ∀ a ∈ as, ∀ Γ', Ext Γ Γ' → HasType T Γ' a typeE) : HasType T Γ (tyNode V name prov as) typeE := by
  have h0 := fun a ha => h a ha Γ (Ext.rfl' Γ)
  unfold tyNode
  split
  · split
    · exact .sort rfl
    · exact hV.opT _ _ 0 Γ (Ext.rfl' Γ)
  · next a c =>
    split
    · exact pi_hasType (h0 _ List.mem_cons_self) (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact foldl_hasType [a, c] _ (hV.opT _ _ 2 Γ (Ext.rfl' Γ)) h0
  · exact foldl_hasType _ _ (hV.opT _ _ _ Γ (Ext.rfl' Γ)) h0

mutual
/-- A HOL type is a `Type`. -/
theorem trTy_hasType' {V : Val} {T : TCtx} {b : Nat} : (t : HolType) → {Γ : LCtx} → V.TyOk T b Γ →
    HasType T Γ (trTy V t) typeE
  | .mk _ (.var s), Γ, hV => by simpa only [trTy] using hV.tvT s Γ (Ext.rfl' Γ)
  | .mk _ (.op name prov args), Γ, hV => by
    simp only [trTy]
    exact tyNode_hasType hV name prov _ (clean_trTyList hV.tvC hV.opC args)
      fun a ha Γ' hΓ => trTyList_hasType' args (hV.mono hΓ) a ha
theorem trTyList_hasType' {V : Val} {T : TCtx} {b : Nat} : (ts : List HolType) → {Γ : LCtx} → V.TyOk T b Γ →
    ∀ a ∈ trTyList V ts, HasType T Γ a typeE
  | [], _, _, _, h => by simp [trTyList] at h
  | t :: ts, Γ, hV, a, h => by
    simp only [trTyList, List.mem_cons] at h
    rcases h with rfl | h
    · exact trTy_hasType' t hV
    · exact trTyList_hasType' ts hV a h
end

theorem trTy_hasType {V : Val} {T : TCtx} {b : Nat} (t : HolType) {Γ : LCtx} (hV : V.Ok T b Γ) :
    HasType T Γ (trTy V t) typeE := trTy_hasType' t hV.toTyOk

theorem trTy_bool (V : Val) (i : Nat) : trTy V (boolAt i) = propE := by
  simp [boolAt, trTy, trTyList, tyNode]

theorem trTy_arrow (V : Val) (i : Nat) (a b : HolType) :
    trTy V (arrowAt i a b) = .forallE (trTy V a) (trTy V b) := by
  simp [arrowAt, trTy, trTyList, tyNode]

mutual
theorem trTy_congr {V V' : Val} (htv : V.tv = V'.tv) (hop : V.op = V'.op) : (t : HolType) → trTy V t = trTy V' t
  | .mk _ (.var s) => by simp only [trTy, htv]
  | .mk _ (.op name prov args) => by simp only [trTy, trTyList_congr htv hop args, tyNode, hop]
theorem trTyList_congr {V V' : Val} (htv : V.tv = V'.tv) (hop : V.op = V'.op) :
    (ts : List HolType) → trTyList V ts = trTyList V' ts
  | [] => rfl
  | t :: ts => by simp only [trTyList, trTy_congr htv hop t, trTyList_congr htv hop ts]
end

/-! ## Constants -/

theorem eqDom?_spec {ty α : HolType} (h : eqDom? ty = some α) (V : Val) :
    trTy V ty = .forallE (trTy V α) (.forallE (trTy V α) propE) := by
  unfold eqDom? at h
  split at h
  · split at h
    · next hc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      simp [trTy, trTyList, tyNode]
    · simp at h
  · simp at h

theorem eqHead?_spec {n : OTName} {p : CProv} {ty α : HolType} (h : eqHead? n p ty = some α) (V : Val) :
    trTy V ty = .forallE (trTy V α) (.forallE (trTy V α) propE) := by
  unfold eqHead? at h
  split at h
  · split at h
    · exact eqDom?_spec h V
    · simp at h
  · simp at h

theorem eqDom?_tySubst (σ : String → HolType) {ty α : HolType} (h : eqDom? ty = some α) :
    eqDom? (tySubst σ ty) = some (tySubst σ α) := by
  unfold eqDom? at h
  split at h
  · split at h
    · next hc =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      simp [tySubst, tySubstList, eqDom?]
    · simp at h
  · simp at h

theorem eqHead?_tySubst (σ : String → HolType) {n : OTName} {p : CProv} {ty α : HolType}
    (h : eqHead? n p ty = some α) : eqHead? n p (tySubst σ ty) = some (tySubst σ α) := by
  unfold eqHead? at h ⊢
  split at h
  · split at h
    · next hn => simp only [hn, ite_true]; exact eqDom?_tySubst σ h
    · simp at h
  · simp at h

section
variable {K : Kit} {T : TCtx} (hK : K.Ok T)
include hK

theorem Kit.Ok.eqC (b : Nat) : Clean b K.eq := ⟨hK.range, fun x _ => hK.fvars x⟩

theorem clean_trConst {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (n : OTName) (p : CProv) (ty : HolType) :
    Clean b (trConst K V n p ty) := by
  unfold trConst
  split
  · exact clean_app (hK.eqC b) (hV.tyC _)
  · exact hV.cnC _ _ _

theorem trConst_hasType {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (n : OTName) (p : CProv)
    (ty : HolType) : HasType T Γ (trConst K V n p ty) (trTy V ty) := by
  unfold trConst
  split
  · next α h =>
    rw [eqHead?_spec h V]
    have h1 := HasType.app (hK.eq Γ) (trTy_hasType α hV)
    simpa [Expr.instAt, (hV.tyC α).lift] using h1
  · exact hV.cnT _ _ _ Γ (Ext.rfl' Γ)

/-! ## Terms -/

theorem clean_trTm {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) {ρ : List Expr} (hρ : ∀ e ∈ ρ, Clean b e) :
    (t : Term) → (d : Nat) → (trTm K V ρ d t).bvarRange ≤ d ∧ ∀ x, b ≤ x → (trTm K V ρ d t).hasFVarId x = false
  | .mk _ (.bvar i _), d => by
    simp only [trTm]
    split
    · next h => exact ⟨h, fun _ _ => rfl⟩
    · have hc : Clean b (ρ.getD (i - d) propE) := by
        rw [List.getD_eq_getElem?_getD]
        cases h : ρ[i - d]? with
        | none => exact clean_prop b
        | some e => exact hρ e (List.mem_of_getElem? h)
      exact ⟨by rw [hc.1]; exact Nat.zero_le _, hc.2⟩
  | .mk _ (.fvar n ty), d => ⟨by simp [trTm, (hV.fvC n ty).1], (hV.fvC n ty).2⟩
  | .mk _ (.const n p ty), d =>
    ⟨by simp [trTm, (clean_trConst hK hV n p ty).1], (clean_trConst hK hV n p ty).2⟩
  | .mk _ (.app f a _), d => by
    have h1 := clean_trTm hV hρ f d
    have h2 := clean_trTm hV hρ a d
    exact ⟨by simp only [trTm, Expr.bvarRange]; exact Nat.max_le.mpr ⟨h1.1, h2.1⟩,
      fun x hx => by simp [trTm, Expr.hasFVarId, h1.2 x hx, h2.2 x hx]⟩
  | .mk _ (.abs bty body _), d => by
    have h1 := hV.tyC bty
    have h2 := clean_trTm hV hρ body (d + 1)
    refine ⟨?_, fun x hx => by simp [trTm, Expr.hasFVarId, h1.2 x hx, h2.2 x hx]⟩
    simp only [trTm, Expr.bvarRange, h1.1]
    have := h2.1
    omega

theorem clean_closed {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (t : Term) :
    Clean b (trTm K V [] 0 t) := by
  have h := clean_trTm hK hV (ρ := []) (by simp) t 0
  exact ⟨Nat.le_zero.mp h.1, h.2⟩

/-- Opening the next binder at a closed `a`. -/
theorem inst_trTm {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) {ρ : List Expr} (hρ : ∀ e ∈ ρ, Clean b e)
    {a : Expr} (ha : Clean b a) :
    (t : Term) → (d : Nat) → Expr.instAt d a (trTm K V ρ (d + 1) t) = trTm K V (a :: ρ) d t
  | .mk _ (.bvar i _), d => by
    simp only [trTm]
    rcases Nat.lt_trichotomy i d with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, Expr.instAt]
    · simp [Expr.instAt, ha.lift]
    · have h1 : ¬ i < d + 1 := by omega
      have h2 : ¬ i < d := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = d + 1 + j := ⟨i - (d + 1), by omega⟩
      have hc : Clean b (ρ.getD j propE) := by
        rw [List.getD_eq_getElem?_getD]
        cases h : ρ[j]? with
        | none => exact clean_prop b
        | some e => exact hρ e (List.mem_of_getElem? h)
      rw [ite_eq_right h1, ite_eq_right h2, show d + 1 + j - (d + 1) = j by omega, show d + 1 + j - d = j + 1 by omega,
        hc.inst, List.getD_cons_succ]
  | .mk _ (.fvar n ty), d => by simp only [trTm, (hV.fvC n ty).inst]
  | .mk _ (.const n p ty), d => by simp only [trTm, (clean_trConst hK hV n p ty).inst]
  | .mk _ (.app f a' _), d => by
    simp only [trTm, Expr.instAt, inst_trTm hV hρ ha f d, inst_trTm hV hρ ha a' d]
  | .mk _ (.abs bty body _), d => by
    simp only [trTm, Expr.instAt, (hV.tyC bty).inst, inst_trTm hV hρ ha body (d + 1)]

/-- Abstracting the variable that stood for the next index. -/
theorem abst_trTm {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) {ρ : List Expr} (hρ : ∀ e ∈ ρ, Clean b e)
    {x : Nat} (hx : b ≤ x) :
    (t : Term) → (d : Nat) → Expr.abstractAt x d (trTm K V (.fvar x :: ρ) d t) = trTm K V ρ (d + 1) t
  | .mk _ (.bvar i _), d => by
    simp only [trTm]
    rcases Nat.lt_trichotomy i d with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, Expr.abstractAt]
    · simp [Expr.abstractAt]
    · have h1 : ¬ i < d + 1 := by omega
      have h2 : ¬ i < d := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = d + 1 + j := ⟨i - (d + 1), by omega⟩
      have hc : Clean b (ρ.getD j propE) := by
        rw [List.getD_eq_getElem?_getD]
        cases h : ρ[j]? with
        | none => exact clean_prop b
        | some e => exact hρ e (List.mem_of_getElem? h)
      rw [ite_eq_right h1, ite_eq_right h2, show d + 1 + j - (d + 1) = j by omega, show d + 1 + j - d = j + 1 by omega,
        List.getD_cons_succ, hc.abst hx]
  | .mk _ (.fvar n ty), d => by simp only [trTm, (hV.fvC n ty).abst hx]
  | .mk _ (.const n p ty), d => by simp only [trTm, (clean_trConst hK hV n p ty).abst hx]
  | .mk _ (.app f a' _), d => by
    simp only [trTm, Expr.abstractAt, abst_trTm hV hρ hx f d, abst_trTm hV hρ hx a' d]
  | .mk _ (.abs bty body _), d => by
    simp only [trTm, Expr.abstractAt, (hV.tyC bty).abst hx, abst_trTm hV hρ hx body (d + 1)]

/-- **Typing.** `ρ` gives each context entry a closed expression of its type. -/
theorem trTm_hasType {V : Val} : {Δ : List HolType} → {t : Term} → {τ : HolType} → Wt Δ t τ →
    {b : Nat} → {Γ : LCtx} → V.Ok T b Γ → {ρ : List Expr} → (∀ e ∈ ρ, Clean b e) →
    (∀ i ty, Δ[i]? = some ty → ∀ Γ', Ext Γ Γ' → HasType T Γ' (ρ.getD i propE) (trTy V ty)) →
    HasType T Γ (trTm K V ρ 0 t) (trTy V τ)
  | _, _, _, .bvar _ i ty _ h, _, Γ, _, _, _, hT => by
    simpa [trTm] using hT i ty h Γ (Ext.rfl' Γ)
  | _, _, _, .fvar _ n ty _, _, Γ, hV, _, _, _ => hV.fvT n ty Γ (Ext.rfl' Γ)
  | _, _, _, .const _ n p ty _, _, _, hV, _, _, _ => trConst_hasType hK hV n p ty
  | _, _, _, .app _ f a dom cod iArr _ wf wa, _, _, hV, _, hρ, hT => by
    have h1 := trTm_hasType wf hV hρ hT
    rw [trTy_arrow] at h1
    have h2 := HasType.app h1 (trTm_hasType wa hV hρ hT)
    rwa [Expr.inst1, (hV.tyC cod).inst] at h2
  | _, _, _, .abs _ body bty cod iArr _ wb, b, Γ, hV, ρ, hρ, hT => by
    obtain ⟨x, hx, hf⟩ := exists_fresh Γ b
    have hΓ := Ext.push hf (trTy V bty)
    have h := trTm_hasType wb (hV.mono (Nat.le_succ_of_le hx) hΓ) (ρ := .fvar x :: ρ)
      (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact clean_fvar (Nat.lt_succ_self x)
        · exact (hρ e he).mono (Nat.le_succ_of_le hx))
      (by
        intro i ty hi Γ' hΓ'
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          exact HasType.fvar (hΓ' x _ (find_push Γ x _))
        | succ i => exact hT i ty (by simpa using hi) Γ' (hΓ.trans hΓ'))
    have hl := HasType.lam hf (trTy_hasType bty hV) h
    rw [abst_trTm hK hV hρ hx, (hV.tyC cod).abst hx] at hl
    rw [trTy_arrow]
    exact hl

theorem closed_hasType {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) {t : Term} {τ : HolType}
    (w : Wt [] t τ) : HasType T Γ (trTm K V [] 0 t) (trTy V τ) :=
  trTm_hasType hK w hV (by simp) (by simp)

theorem bool_hasType {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) {t : Term} (w : IsBool t) :
    HasType T Γ (trTm K V [] 0 t) propE := by
  obtain ⟨w⟩ := w
  have := closed_hasType hK hV w
  rwa [trTy_bool] at this

end

/-- A term with no index at `k` or above does not see the environment. -/
theorem trTm_lc (K : Kit) (V : Val) (ρ ρ' : List Expr) : (t : Term) → (k d d' : Nat) → lcAt k t = true → k ≤ d → k ≤ d' →
    trTm K V ρ d t = trTm K V ρ' d' t
  | .mk _ (.bvar i _), k, d, d', h, hd, hd' => by
    simp only [lcAt, decide_eq_true_eq] at h
    simp [trTm, show i < d by omega, show i < d' by omega]
  | .mk _ (.fvar _ _), _, _, _, _, _, _ => rfl
  | .mk _ (.const _ _ _), _, _, _, _, _, _ => rfl
  | .mk _ (.app f a _), k, d, d', h, hd, hd' => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [trTm, trTm_lc K V ρ ρ' f k d d' h.1 hd hd', trTm_lc K V ρ ρ' a k d d' h.2 hd hd']
  | .mk _ (.abs _ body _), k, d, d', h, hd, hd' => by
    simp only [lcAt] at h
    simp only [trTm, trTm_lc K V ρ ρ' body (k + 1) (d + 1) (d' + 1) h (by omega) (by omega)]

theorem trTm_termSubst (K : Kit) (V : Val) (ρ : List Expr) {arg : Term} (ha : lcAt 0 arg = true) :
    (t : Term) → (d : Nat) → trTm K V ρ d (termSubst d arg t) = trTm K V (trTm K V [] 0 arg :: ρ) d t
  | .mk _ (.bvar i _), d => by
    rcases Nat.lt_trichotomy i d with h | rfl | h
    · simp [termSubst, show ¬ i = d by omega, show ¬ d < i by omega, trTm, h]
    · simp [termSubst, trTm, trTm_lc K V ρ [] arg 0 i 0 ha (Nat.zero_le _) (Nat.le_refl 0)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = d + 1 + j := ⟨i - (d + 1), by omega⟩
      simp only [termSubst, show ¬ d + 1 + j = d by omega, h, ite_true, ite_false, trTm,
        show ¬ d + 1 + j - 1 < d by omega, show ¬ d + 1 + j < d by omega]
      rw [show d + 1 + j - 1 - d = j by omega, show d + 1 + j - d = j + 1 by omega, List.getD_cons_succ]
  | .mk _ (.fvar _ _), _ => rfl
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.app f a _), d => by
    simp only [termSubst, trTm, trTm_termSubst K V ρ ha f d, trTm_termSubst K V ρ ha a d]
  | .mk _ (.abs _ body _), d => by
    simp only [termSubst, trTm, trTm_termSubst K V ρ ha body (d + 1)]

/-! ## The three changes of valuation -/

/-- Type variables read through `σ`. -/
def Val.inst (K : Kit) (V : Val) (σ : String → HolType) : Val where
  tv s := trTy V (σ s)
  op := V.op
  cn n p ty := trConst K V n p (tySubst σ ty)
  fv n ty := V.fv n (tySubst σ ty)

/-- Free variables read through `θ`. -/
def Val.sub (K : Kit) (V : Val) (θ : FvMap) : Val where
  tv := V.tv
  op := V.op
  cn := V.cn
  fv n ty := match θ n ty with
    | some p => trTm K V [] 0 p.1
    | none => V.fv n ty

/-- The free variable `n : ty` set to the local variable `x`. -/
def Val.upd (V : Val) (n : OTName) (ty : HolType) (x : Nat) : Val where
  tv := V.tv
  op := V.op
  cn := V.cn
  fv m ty' := if m = n ∧ ty' = ty then .fvar x else V.fv m ty'

mutual
theorem trTy_inst (K : Kit) (V : Val) (σ : String → HolType) : (t : HolType) →
    trTy (V.inst K σ) t = trTy V (tySubst σ t)
  | .mk _ (.var s) => by simp [trTy, tySubst, Val.inst]
  | .mk _ (.op name prov args) => by
    simp only [trTy, tySubst, trTyList_inst K V σ args]
    rfl
theorem trTyList_inst (K : Kit) (V : Val) (σ : String → HolType) : (ts : List HolType) →
    trTyList (V.inst K σ) ts = trTyList V (tySubstList σ ts)
  | [] => rfl
  | t :: ts => by simp only [trTyList, tySubstList, trTy_inst K V σ t, trTyList_inst K V σ ts]
end

theorem trConst_inst (K : Kit) (V : Val) (σ : String → HolType) (n : OTName) (p : CProv) (ty : HolType) :
    trConst K (V.inst K σ) n p ty = trConst K V n p (tySubst σ ty) := by
  cases h : eqHead? n p ty with
  | none => simp only [trConst, h]; rfl
  | some α => simp only [trConst, h, eqHead?_tySubst σ h, trTy_inst]

theorem trTm_inst (K : Kit) (V : Val) (σ : String → HolType) (ρ : List Expr) : (t : Term) → (d : Nat) →
    trTm K (V.inst K σ) ρ d t = trTm K V ρ d (tmTySubst σ t)
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.fvar _ _), _ => rfl
  | .mk _ (.const n p ty), _ => by simp only [trTm, tmTySubst, trConst_inst]
  | .mk _ (.app f a _), d => by simp only [trTm, tmTySubst, trTm_inst K V σ ρ f d, trTm_inst K V σ ρ a d]
  | .mk _ (.abs bty body _), d => by
    simp only [trTm, tmTySubst, trTm_inst K V σ ρ body (d + 1), trTy_inst]

theorem trConst_congr (K : Kit) {V V' : Val} (htv : V.tv = V'.tv) (hop : V.op = V'.op) (hcn : V.cn = V'.cn)
    (n : OTName) (p : CProv) (ty : HolType) : trConst K V n p ty = trConst K V' n p ty := by
  unfold trConst
  split
  · rw [trTy_congr htv hop]
  · rw [hcn]

theorem trTm_sub (K : Kit) (V : Val) (θ : FvMap) (ρ : List Expr) : (t : Term) → (d : Nat) →
    trTm K (V.sub K θ) ρ d t = trTm K V ρ d (fvSubst θ t)
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.fvar n ty), d => by
    simp only [trTm, fvSubst, Val.sub]
    cases h : θ n ty with
    | none => rfl
    | some p => exact (trTm_lc K V ρ [] p.1 0 d 0 (wt_lc p.2) (Nat.zero_le _) (Nat.le_refl 0)).symm
  | .mk _ (.const n p ty), _ => trConst_congr K (V := V.sub K θ) (V' := V) rfl rfl rfl n p ty
  | .mk _ (.app f a _), d => by simp only [trTm, fvSubst, trTm_sub K V θ ρ f d, trTm_sub K V θ ρ a d]
  | .mk _ (.abs bty body _), d => by
    simp only [trTm, fvSubst, trTm_sub K V θ ρ body (d + 1)]
    rw [trTy_congr (V := V.sub K θ) (V' := V) rfl rfl]

/-- A term that does not mention the variable does not see its new value. -/
theorem trTm_upd (K : Kit) (V : Val) (n : OTName) (ty : HolType) (x : Nat) (ρ : List Expr) : (t : Term) →
    (d : Nat) → fvFree n ty t → trTm K (V.upd n ty x) ρ d t = trTm K V ρ d t
  | .mk _ (.bvar _ _), _, _ => rfl
  | .mk _ (.fvar m ty'), _, h => by
    simp only [fvFree, leafAll] at h
    simp only [trTm, Val.upd, ite_eq_right h]
  | .mk _ (.const m p ty'), _, _ => trConst_congr K (V := V.upd n ty x) (V' := V) rfl rfl rfl m p ty'
  | .mk _ (.app f a _), d, h => by
    simp only [trTm, trTm_upd K V n ty x ρ f d h.1, trTm_upd K V n ty x ρ a d h.2]
  | .mk _ (.abs bty body _), d, h => by
    simp only [trTm, trTm_upd K V n ty x ρ body (d + 1) h.2]
    rw [trTy_congr (V := V.upd n ty x) (V' := V) rfl rfl]

section
variable {K : Kit} {T : TCtx} (hK : K.Ok T)
include hK

/-- Closing `n : ty` in the source is reading it as `x` and abstracting `x`. -/
theorem trTm_close {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (n : OTName) (ty : HolType) {x : Nat}
    (hx : b ≤ x) : (t : Term) → (d : Nat) → lcAt d t = true →
    trTm K V [] (d + 1) (closeFv d n ty t) = Expr.abstractAt x d (trTm K (V.upd n ty x) [] d t)
  | .mk _ (.bvar i _), d, h => by
    simp only [lcAt, decide_eq_true_eq] at h
    simp [closeFv, trTm, h, Nat.lt_succ_of_lt h, Expr.abstractAt]
  | .mk _ (.fvar m ty'), d, _ => by
    by_cases h : m = n ∧ ty' = ty
    · simp [closeFv, h, trTm, Val.upd, Expr.abstractAt]
    · simp only [closeFv, ite_eq_right h, trTm, Val.upd, (hV.fvC m ty').abst hx]
  | .mk _ (.const m p ty'), d, _ => by
    simp only [closeFv, trTm]
    rw [trConst_congr K (V := V.upd n ty x) (V' := V) rfl rfl rfl, (clean_trConst hK hV m p ty').abst hx]
  | .mk _ (.app f a _), d, h => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [closeFv, trTm, Expr.abstractAt, trTm_close hV n ty hx f d h.1, trTm_close hV n ty hx a d h.2]
  | .mk _ (.abs bty body _), d, h => by
    simp only [lcAt] at h
    simp only [closeFv, trTm, Expr.abstractAt, trTm_close hV n ty hx body (d + 1) h]
    rw [trTy_congr (V := V.upd n ty x) (V' := V) rfl rfl, (hV.tyC bty).abst hx]

theorem Val.Ok.inst {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (σ : String → HolType) :
    (V.inst K σ).Ok T b Γ where
  tvC s := hV.tyC (σ s)
  opC := hV.opC
  cnC n p ty := clean_trConst hK hV n p _
  fvC n ty := hV.fvC n _
  tvT s Γ' h := trTy_hasType (σ s) (hV.mono (Nat.le_refl b) h)
  opT := hV.opT
  cnT n p ty Γ' h := by
    rw [trTy_inst]
    exact trConst_hasType hK (hV.mono (Nat.le_refl b) h) n p _
  fvT n ty Γ' h := by
    rw [trTy_inst]
    exact hV.fvT n _ Γ' h

theorem Val.Ok.sub {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (θ : FvMap) :
    (V.sub K θ).Ok T b Γ where
  tvC := hV.tvC
  opC := hV.opC
  cnC := hV.cnC
  fvC n ty := by
    simp only [Val.sub]
    split
    · exact clean_closed hK hV _
    · exact hV.fvC n ty
  tvT := hV.tvT
  opT := hV.opT
  cnT n p ty Γ' h := by
    rw [trTy_congr (V := V.sub K θ) (V' := V) rfl rfl]
    exact hV.cnT n p ty Γ' h
  fvT n ty Γ' h := by
    rw [trTy_congr (V := V.sub K θ) (V' := V) rfl rfl]
    simp only [Val.sub]
    split
    · next p _ => exact closed_hasType hK (hV.mono (Nat.le_refl b) h) p.2
    · exact hV.fvT n ty Γ' h

omit hK in
theorem Val.Ok.upd {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (n : OTName) (ty : HolType) {x : Nat}
    (hx : b ≤ x) (hf : Γ.fresh x = true) : (V.upd n ty x).Ok T (x + 1) (.cdecl x (trTy V ty) :: Γ) := by
  have h := hV.mono (Nat.le_succ_of_le hx) (Ext.push hf (trTy V ty))
  have hty : ∀ t, trTy (V.upd n ty x) t = trTy V t := trTy_congr rfl rfl
  refine ⟨⟨h.tvC, h.opC, h.tvT, h.opT⟩, h.cnC, ?_, ?_, ?_⟩
  · intro m ty'
    simp only [Val.upd]
    split
    · exact clean_fvar (Nat.lt_succ_self x)
    · exact h.fvC m ty'
  · intro m p ty' Γ' hΓ
    rw [hty]
    exact h.cnT m p ty' Γ' hΓ
  · intro m ty' Γ' hΓ
    rw [hty]
    simp only [Val.upd]
    split
    · next hc =>
      rw [hc.2]
      exact HasType.fvar (hΓ x _ (find_push Γ x _))
    · exact h.fvT m ty' Γ' hΓ

/-! ## Proof terms for the five facts, applied -/

variable {V : Val} {b : Nat} {Γ : LCtx}

/-- Substitution into the statements of the facts, at closed arguments. -/
macro "kit_simp" "at" h:ident : tactic =>
  `(tactic| simp only [Expr.inst1, Kit.mkEq, Expr.instAt, Expr.liftLoose, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
      Nat.reduceSub, Nat.reduceAdd, Nat.not_lt_zero, ite_true, ite_false, ↓reduceIte, *] at $h:ident)

theorem mkEq_hasType {A l r : Expr} (hAc : Clean b A) (hA : HasType T Γ A typeE) (hl : HasType T Γ l A)
    (hr : HasType T Γ r A) : HasType T Γ (K.mkEq A l r) propE := by
  have h := HasType.app (hK.eq Γ) hA
  simp only [Expr.inst1, Expr.instAt, Nat.lt_irrefl, ↓reduceIte, hAc.lift] at h
  have h1 := HasType.app h hl
  simp only [Expr.inst1, Expr.instAt, hAc.inst] at h1
  exact HasType.app h1 hr

/-- An equation whose sides convert. -/
theorem mkEq_conv {p A l l' r r' : Expr} (hAc : Clean b A) (hA : HasType T Γ A typeE)
    (hp : HasType T Γ p (K.mkEq A l r)) (hl : DefEq T Γ l l' A) (hr : DefEq T Γ r r' A) :
    HasType T Γ p (K.mkEq A l' r') := by
  have h := HasType.app (hK.eq Γ) hA
  simp only [Expr.inst1, Expr.instAt, Nat.lt_irrefl, ↓reduceIte, hAc.lift] at h
  have h1 := DefEq.congApp (.refl h) hl
  simp only [Expr.inst1, Expr.instAt, hAc.inst] at h1
  exact .conv hp (DefEq.congApp h1 hr)

theorem refl_proof {A a : Expr} (hAc : Clean b A) (hac : Clean b a) (hA : HasType T Γ A typeE)
    (ha : HasType T Γ a A) : HasType T Γ (.app (.app K.refl A) a) (K.mkEq A a a) := by
  have ie := (hK.eqC b).inst
  have iA := hAc.inst; have lA := hAc.lift; have ia := hac.inst; have la := hac.lift
  have h := HasType.app (hK.refl Γ) hA
  kit_simp at h
  have h := HasType.app h ha
  kit_simp at h
  exact h

theorem mp_proof {P Q h p : Expr} (hPc : Clean b P) (hQc : Clean b Q) (hP : HasType T Γ P propE)
    (hQ : HasType T Γ Q propE) (hh : HasType T Γ h (K.mkEq propE P Q)) (hp : HasType T Γ p P) :
    HasType T Γ (.app (.app (.app (.app K.mp P) Q) h) p) Q := by
  have ie := (hK.eqC b).inst
  have iP := hPc.inst; have lP := hPc.lift; have iQ := hQc.inst; have lQ := hQc.lift
  have h1 := HasType.app (hK.mp Γ) hP
  kit_simp at h1
  have h2 := HasType.app h1 hQ
  kit_simp at h2
  have h3 := HasType.app h2 hh
  kit_simp at h3
  have h4 := HasType.app h3 hp
  kit_simp at h4
  exact h4

theorem congr_proof {A B f g x y h₁ h₂ : Expr} (hAc : Clean b A) (hBc : Clean b B) (hfc : Clean b f)
    (hgc : Clean b g) (hxc : Clean b x) (hyc : Clean b y) (hA : HasType T Γ A typeE) (hB : HasType T Γ B typeE)
    (hf : HasType T Γ f (.forallE A B)) (hg : HasType T Γ g (.forallE A B)) (hx : HasType T Γ x A)
    (hy : HasType T Γ y A) (h₁T : HasType T Γ h₁ (K.mkEq (.forallE A B) f g)) (h₂T : HasType T Γ h₂ (K.mkEq A x y)) :
    ∃ p, HasType T Γ p (K.mkEq B (.app f x) (.app g y)) := by
  have ie := (hK.eqC b).inst
  have iA := hAc.inst; have lA := hAc.lift; have iB := hBc.inst; have lB := hBc.lift
  have if' := hfc.inst; have lf := hfc.lift; have ig := hgc.inst; have lg := hgc.lift
  have ix := hxc.inst; have lx := hxc.lift; have iy := hyc.inst; have ly := hyc.lift
  have h := HasType.app (hK.congr Γ) hA
  kit_simp at h
  have h := HasType.app h hB
  kit_simp at h
  have h := HasType.app h hf
  kit_simp at h
  have h := HasType.app h hg
  kit_simp at h
  have h := HasType.app h hx
  kit_simp at h
  have h := HasType.app h hy
  kit_simp at h
  have h := HasType.app h h₁T
  kit_simp at h
  have h := HasType.app h h₂T
  kit_simp at h
  exact ⟨_, h⟩

theorem ext_proof {A B f g h₁ : Expr} (hAc : Clean b A) (hBc : Clean b B) (hfc : Clean b f) (hgc : Clean b g)
    (hA : HasType T Γ A typeE) (hB : HasType T Γ B typeE) (hf : HasType T Γ f (.forallE A B))
    (hg : HasType T Γ g (.forallE A B))
    (h₁T : HasType T Γ h₁ (.forallE A (K.mkEq B (.app f (.bvar 0)) (.app g (.bvar 0))))) :
    ∃ p, HasType T Γ p (K.mkEq (.forallE A B) f g) := by
  have ie := (hK.eqC b).inst
  have iA := hAc.inst; have lA := hAc.lift; have iB := hBc.inst; have lB := hBc.lift
  have if' := hfc.inst; have lf := hfc.lift; have ig := hgc.inst; have lg := hgc.lift
  have h := HasType.app (hK.ext Γ) hA
  kit_simp at h
  have h := HasType.app h hB
  kit_simp at h
  have h := HasType.app h hf
  kit_simp at h
  have h := HasType.app h hg
  kit_simp at h
  have h := HasType.app h h₁T
  kit_simp at h
  exact ⟨_, h⟩

theorem pext_proof {P Q h₁ h₂ : Expr} (hPc : Clean b P) (hQc : Clean b Q) (hP : HasType T Γ P propE)
    (hQ : HasType T Γ Q propE) (h₁T : HasType T Γ h₁ (.forallE P Q)) (h₂T : HasType T Γ h₂ (.forallE Q P)) :
    ∃ p, HasType T Γ p (K.mkEq propE P Q) := by
  have ie := (hK.eqC b).inst
  have iP := hPc.inst; have lP := hPc.lift; have iQ := hQc.inst; have lQ := hQc.lift
  have h := HasType.app (hK.pext Γ) hP
  kit_simp at h
  have h := HasType.app h hQ
  kit_simp at h
  have h := HasType.app h h₁T
  kit_simp at h
  have h := HasType.app h h₂T
  kit_simp at h
  exact ⟨_, h⟩

end

/-! ## Derivations -/

/-- `t` is inhabited in `Γ` and in every extension of it. -/
def Inh (K : Kit) (T : TCtx) (V : Val) (Γ : LCtx) (t : Term) : Prop :=
  ∀ Γ', Ext Γ Γ' → ∃ p, HasType T Γ' p (trTm K V [] 0 t)

theorem Inh.mono {K : Kit} {T : TCtx} {V : Val} {Γ Γ' : LCtx} {t : Term} (h : Inh K T V Γ t) (hΓ : Ext Γ Γ') :
    Inh K T V Γ' t := fun Γ₂ h₂ => h Γ₂ (hΓ.trans h₂)

/-- A sequent under a valuation: inhabited hypotheses give an inhabited conclusion. -/
def SeqInh (K : Kit) (T : TCtx) (V : Val) (Γ : LCtx) (hs : List Term) (c : Term) : Prop :=
  (∀ h ∈ hs, Inh K T V Γ h) → Inh K T V Γ c

/-- A class of valuations closed under the moves of `instTy`, `instTm` and `absThm`. A theory with axioms
holds in some class only, as in `HolMeta.MClass`. -/
structure VClass (K : Kit) (T : TCtx) where
  mem : Val → Nat → LCtx → Prop
  ok : ∀ {V b Γ}, mem V b Γ → V.Ok T b Γ
  mono : ∀ {V b b' Γ Γ'}, mem V b Γ → b ≤ b' → Ext Γ Γ' → mem V b' Γ'
  inst : ∀ {V b Γ}, mem V b Γ → ∀ σ, mem (V.inst K σ) b Γ
  sub : ∀ {V b Γ}, mem V b Γ → ∀ θ, mem (V.sub K θ) b Γ
  upd : ∀ {V b Γ}, mem V b Γ → ∀ n ty x, b ≤ x → Γ.fresh x = true →
    mem (V.upd n ty x) (x + 1) (.cdecl x (trTy V ty) :: Γ)

/-- Every valuation that respects types. -/
def allVals {K : Kit} {T : TCtx} (hK : K.Ok T) : VClass K T where
  mem V b Γ := V.Ok T b Γ
  ok h := h
  mono h hb hΓ := h.mono hb hΓ
  inst h σ := h.inst hK σ
  sub h θ := h.sub hK θ
  upd h n ty _ hx hf := h.upd n ty hx hf

theorem trTm_semEq (K : Kit) (V : Val) (l r : Term) (α : HolType) (ρ : List Expr) (d : Nat) :
    trTm K V ρ d (semEqTerm l r α) = K.mkEq (trTy V α) (trTm K V ρ d l) (trTm K V ρ d r) := by
  simp [semEqTerm, trTm, trConst, eqHead?, eqDom?, arrowAt, boolAt, Kit.mkEq]

section
variable {K : Kit} {T : TCtx} (hK : K.Ok T)
include hK

/-- `fun (h : P) => p`. -/
theorem lam_inh {b : Nat} {Γ : LCtx} {P Q : Expr} (hQc : Clean b Q) (hP : HasType T Γ P propE)
    (h : ∀ x, b ≤ x → Γ.fresh x = true → ∃ p, HasType T (.cdecl x P :: Γ) p Q) :
    ∃ p, HasType T Γ p (.forallE P Q) := by
  obtain ⟨x, hx, hf⟩ := exists_fresh Γ b
  obtain ⟨p, hp⟩ := h x hx hf
  have hl := HasType.lam hf hP hp
  rw [hQc.abst hx] at hl
  exact ⟨_, hl⟩

/-- **A HOL derivation has a Lean proof term.** Under a valuation of the class, a derivable sequent whose
hypotheses are inhabited has an inhabited conclusion. -/
theorem deriv_to_lean (C : VClass K T) {axs : List (List Term × Term)}
    (hax : ∀ V b Γ, C.mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K T V Γ hs c)
    {hs : List Term} {c : Term} (d : Deriv axs hs c) :
    ∀ V b Γ, C.mem V b Γ → SeqInh K T V Γ hs c := by
  induction d with
  | ax hs c hm _ _ => exact fun V b Γ hV => hax V b Γ hV hs c hm
  | refl t α w =>
    intro V b Γ hV _ Γ' hΓ
    obtain ⟨w⟩ := w
    have hV' := (C.ok hV).mono (Nat.le_refl b) hΓ
    rw [trTm_semEq]
    exact ⟨_, refl_proof hK (hV'.tyC α) (clean_closed hK hV' t) (trTy_hasType α hV') (closed_hasType hK hV' w)⟩
  | assume t _ => exact fun V b Γ _ hh => hh t List.mem_cons_self
  | eqMp h₁ h₂ l r d₁ _ ih₁ ih₂ =>
    intro V b Γ hV hh Γ' hΓ
    obtain ⟨⟨w⟩, _⟩ := deriv_wt d₁
    obtain ⟨_, wl, wr⟩ := wt_semEq_inv w
    have hV' := (C.ok hV).mono (Nat.le_refl b) hΓ
    obtain ⟨h, h₁T⟩ := ih₁ V b Γ hV (fun x hx => hh x (List.mem_append_left _ hx)) Γ' hΓ
    obtain ⟨p, h₂T⟩ := ih₂ V b Γ hV (fun x hx => hh x (List.mem_append_right _ hx)) Γ' hΓ
    rw [trTm_semEq, trTy_bool] at h₁T
    exact ⟨_, mp_proof hK (clean_closed hK hV' l) (clean_closed hK hV' r) (bool_hasType hK hV' wl)
      (bool_hasType hK hV' wr) h₁T h₂T⟩
  | absThm hs l r α name ty d' hfree ih =>
    intro V b Γ hV hh Γ' hΓ
    obtain ⟨⟨w⟩, _⟩ := deriv_wt d'
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    have hM := C.mono hV (Nat.le_refl b) hΓ
    have hV' := C.ok hM
    -- both sides as functions
    have hfun : ∀ t, Wt [] t α → HasType T Γ' (.lam (trTy V ty) (trTm K V [] 1 (closeFv 0 name ty t)))
        (.forallE (trTy V ty) (trTy V α)) := by
      intro t wt
      have := closed_hasType hK hV' (Wt.abs [] _ ty α 0 0 (closeWt name ty wt))
      rwa [trTy_arrow] at this
    have hcl : ∀ t, Clean b (.lam (trTy V ty) (trTm K V [] 1 (closeFv 0 name ty t))) := by
      intro t
      have := clean_closed hK hV' (mkAbsT ty (closeFv 0 name ty t) α)
      exact this
    rw [trTm_semEq, trTy_arrow]
    have hA := trTy_hasType ty hV'
    have cA := hV'.tyC ty
    have cB := hV'.tyC α
    obtain ⟨x, hx, hf⟩ := exists_fresh Γ' b
    have hE := Ext.push hf (trTy V ty)
    have hMx := C.upd hM name ty x hx hf
    obtain ⟨p, hp⟩ := ih _ _ _ hMx (fun h hm Γ₂ h₂ => by
      rw [trTm_upd K V name ty x [] h 0 (hfree h hm)]
      exact hh h hm Γ₂ ((hΓ.trans hE).trans h₂)) _ (Ext.rfl' _)
    rw [trTm_semEq, trTy_congr (V := V.upd name ty x) (V' := V) rfl rfl] at hp
    have hVx := hV'.mono (Nat.le_refl b) hE
    -- each function at the new variable is the side the premise speaks of
    have hside : ∀ t, Wt [] t α → DefEq T (.cdecl x (trTy V ty) :: Γ')
        (trTm K (V.upd name ty x) [] 0 t)
        (.app (.lam (trTy V ty) (trTm K V [] 1 (closeFv 0 name ty t))) (.fvar x)) (trTy V α) := by
      intro t wt
      have hF := closed_hasType hK hVx (Wt.abs [] _ ty α 0 0 (closeWt name ty wt))
      rw [trTy_arrow] at hF
      have hbeta := DefEq.beta hF (HasType.fvar (find_push Γ' x (trTy V ty)))
      rw [Expr.inst1, Expr.inst1, cB.inst, show ([] : List HolType).length = 0 from rfl,
        trTm_close hK hV' name ty hx t 0 (wt_lc wt),
        inst_abstract x _ 0 (clean_trTm hK (C.ok hMx) (ρ := []) (by simp) t 0).1] at hbeta
      rw [trTm_close hK hV' name ty hx t 0 (wt_lc wt)]
      exact .symm hbeta
    have hp' := mkEq_conv hK cB (trTy_hasType α hVx) hp (hside l wl) (hside r wr)
    have hl := HasType.lam hf hA hp'
    simp only [Kit.mkEq, Expr.abstractAt, (hK.eqC b).abst hx, cB.abst hx, cA.abst hx, ite_true] at hl
    have hbody : ∀ t, Expr.abstractAt x 1 (trTm K V [] 1 (closeFv 0 name ty t)) =
        trTm K V [] 1 (closeFv 0 name ty t) := fun t =>
      Expr.abstractAt_of_not_hasFVarId _ x 1 ((clean_trTm hK hV' (ρ := []) (by simp) _ 1).2 x hx)
    simp only [Nat.zero_add, hbody] at hl
    exact ext_proof hK cA cB (hcl l) (hcl r) hA (trTy_hasType α hV') (hfun l wl) (hfun r wr) hl
  | appThm h₁ h₂ f g x y a c d₁ d₂ ih₁ ih₂ =>
    intro V b Γ hV hh Γ' hΓ
    obtain ⟨⟨w₁⟩, _⟩ := deriv_wt d₁
    obtain ⟨⟨w₂⟩, _⟩ := deriv_wt d₂
    obtain ⟨_, ⟨wf⟩, ⟨wg⟩⟩ := wt_semEq_inv w₁
    obtain ⟨_, ⟨wx⟩, ⟨wy⟩⟩ := wt_semEq_inv w₂
    have hV' := (C.ok hV).mono (Nat.le_refl b) hΓ
    obtain ⟨p, h₁T⟩ := ih₁ V b Γ hV (fun x hx => hh x (List.mem_append_left _ hx)) Γ' hΓ
    obtain ⟨q, h₂T⟩ := ih₂ V b Γ hV (fun x hx => hh x (List.mem_append_right _ hx)) Γ' hΓ
    rw [trTm_semEq] at h₁T h₂T ⊢
    rw [trTy_arrow] at h₁T
    have hf := closed_hasType hK hV' wf
    have hg := closed_hasType hK hV' wg
    rw [trTy_arrow] at hf hg
    exact congr_proof hK (hV'.tyC a) (hV'.tyC c) (clean_closed hK hV' f) (clean_closed hK hV' g)
      (clean_closed hK hV' x) (clean_closed hK hV' y) (trTy_hasType a hV') (trTy_hasType c hV') hf hg
      (closed_hasType hK hV' wx) (closed_hasType hK hV' wy) h₁T h₂T
  | deduct h₁ h₂ t u d₁ d₂ ih₁ ih₂ =>
    intro V b Γ hV hh Γ' hΓ
    obtain ⟨wt, _⟩ := deriv_wt d₁
    obtain ⟨wu, _⟩ := deriv_wt d₂
    have hM := C.mono hV (Nat.le_refl b) hΓ
    have hV' := C.ok hM
    have ht := bool_hasType hK hV' wt
    have hu := bool_hasType hK hV' wu
    have ct := clean_closed hK hV' t
    have cu := clean_closed hK hV' u
    -- a hypothesis named by the new variable
    have var : ∀ (s : Term) (x : Nat), Inh K T V (.cdecl x (trTm K V [] 0 s) :: Γ') s := fun s x Γ₂ h₂ =>
      ⟨_, HasType.fvar (h₂ x _ (find_push Γ' x _))⟩
    obtain ⟨p, hp⟩ := lam_inh hK (P := trTm K V [] 0 t) cu ht fun x hx hf => by
      have hE := Ext.push hf (trTm K V [] 0 t)
      refine ih₂ V b _ (C.mono hM (Nat.le_refl b) hE) (fun h hm => ?_) _ (Ext.rfl' _)
      by_cases he : h = t
      · subst he; exact var h x
      · exact (hh h (List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simpa using he⟩))).mono (hΓ.trans hE)
    obtain ⟨q, hq⟩ := lam_inh hK (P := trTm K V [] 0 u) ct hu fun x hx hf => by
      have hE := Ext.push hf (trTm K V [] 0 u)
      refine ih₁ V b _ (C.mono hM (Nat.le_refl b) hE) (fun h hm => ?_) _ (Ext.rfl' _)
      by_cases he : h = u
      · subst he; exact var h x
      · exact (hh h (List.mem_append_left _ (List.mem_filter.mpr ⟨hm, by simpa using he⟩))).mono (hΓ.trans hE)
    rw [trTm_semEq, trTy_bool]
    exact pext_proof hK ct cu ht hu hp hq
  | beta bty body cod arg wb wa =>
    intro V b Γ hV _ Γ' hΓ
    obtain ⟨wb⟩ := wb
    obtain ⟨wa⟩ := wa
    have hV' := (C.ok hV).mono (Nat.le_refl b) hΓ
    have hf := closed_hasType hK hV' (Wt.abs [] body bty cod 0 0 wb)
    rw [trTy_arrow] at hf
    have ha := closed_hasType hK hV' wa
    have hbeta := DefEq.beta hf ha
    rw [Expr.inst1, Expr.inst1, (hV'.tyC cod).inst, inst_trTm hK hV' (by simp) (clean_closed hK hV' arg),
      ← trTm_termSubst K V [] (wt_lc wa)] at hbeta
    rw [trTm_semEq]
    have hA := trTy_hasType cod hV'
    have hc := clean_closed hK hV' (mkAppT (mkAbsT bty body cod) arg cod)
    have h1 := refl_proof hK (hV'.tyC cod) hc hA hbeta.left
    exact ⟨_, mkEq_conv hK (hV'.tyC cod) hA h1 (.refl hbeta.left) hbeta⟩
  | instTy hs c σ _ ih =>
    intro V b Γ hV hh Γ' hΓ
    have h := ih (V.inst K σ) b Γ (C.inst hV σ) (fun h hm Γ₂ h₂ => by
      rw [trTm_inst]
      exact hh _ (List.mem_map_of_mem hm) Γ₂ h₂) Γ' hΓ
    rwa [trTm_inst] at h
  | instTm hs c θ _ ih =>
    intro V b Γ hV hh Γ' hΓ
    have h := ih (V.sub K θ) b Γ (C.sub hV θ) (fun h hm Γ₂ h₂ => by
      rw [trTm_sub]
      exact hh _ (List.mem_map_of_mem hm) Γ₂ h₂) Γ' hΓ
    rwa [trTm_sub] at h
  | weaken hs hs' c _ hsub _ ih => exact fun V b Γ hV hh => ih V b Γ hV fun h hm => hh h (hsub h hm)

end

/-! ## Sequents as closed propositions -/

section
variable {K : Kit} {T : TCtx} (hK : K.Ok T)
include hK

theorem trSeq_clean {V : Val} {b : Nat} {Γ : LCtx} (hV : V.Ok T b Γ) (c : Term) :
    (hs : List Term) → Clean b (trSeq K V hs c)
  | [] => clean_closed hK hV c
  | h :: hs => clean_pi (clean_closed hK hV h) (trSeq_clean hV c hs)

/-- The translated sequent is a proposition. -/
theorem trSeq_hasType {V : Val} {b : Nat} {c : Term} (hc : IsBool c) : (hs : List Term) → (∀ h ∈ hs, IsBool h) →
    {Γ : LCtx} → V.Ok T b Γ → HasType T Γ (trSeq K V hs c) propE
  | [], _, _, hV => bool_hasType hK hV hc
  | h :: hs, hb, _, hV => imp_hasType (bool_hasType hK hV (hb h List.mem_cons_self)) (trSeq_clean hK hV c hs)
      fun _ hΓ => trSeq_hasType hc hs (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (hV.mono (Nat.le_refl b) hΓ)

theorem trSeq_inh {V : Val} {b : Nat} {c : Term} : (hs : List Term) → (∀ h ∈ hs, IsBool h) →
    {Γ : LCtx} → V.Ok T b Γ → (∀ Γ', Ext Γ Γ' → SeqInh K T V Γ' hs c) → ∃ p, HasType T Γ p (trSeq K V hs c)
  | [], _, Γ, _, h => h Γ (Ext.rfl' Γ) (by simp) Γ (Ext.rfl' Γ)
  | a :: hs, hb, Γ, hV, h =>
    lam_inh hK (trSeq_clean hK hV c hs) (bool_hasType hK hV (hb a List.mem_cons_self)) fun x _ hf =>
      have hE := Ext.push hf (trTm K V [] 0 a)
      trSeq_inh hs (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (hV.mono (Nat.le_refl b) hE)
        fun Γ' hΓ hh => h Γ' (hE.trans hΓ) fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun Γ₂ h₂ => ⟨_, HasType.fvar (h₂ x _ (hΓ x _ (find_push Γ x _)))⟩
          · exact hh y hy

/-- **A derivable sequent, as one Lean proposition, has a proof term.** -/
theorem deriv_to_lean_seq (C : VClass K T) {axs : List (List Term × Term)}
    (hax : ∀ V b Γ, C.mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K T V Γ hs c)
    {hs : List Term} {c : Term} (d : Deriv axs hs c) {V : Val} {b : Nat} {Γ : LCtx} (hV : C.mem V b Γ) :
    ∃ p, HasType T Γ p (trSeq K V hs c) :=
  trSeq_inh hK hs (deriv_wt d).2 (C.ok hV) fun _ hΓ => deriv_to_lean hK C hax d V b _ (C.mono hV (Nat.le_refl b) hΓ)

/-- Without axioms the class is all valuations. -/
theorem deriv_to_lean_pure {hs : List Term} {c : Term} (d : Deriv [] hs c) {V : Val} {b : Nat} {Γ : LCtx}
    (hV : V.Ok T b Γ) : ∃ p, HasType T Γ p (trSeq K V hs c) :=
  deriv_to_lean_seq hK (allVals hK) (fun _ _ _ _ _ _ h => by simp at h) d hV

end

/-- A proof of `goal` from a hypothesis `x : P`, applied to a proof of `P`. -/
theorem discharge {T : TCtx} {Γ : LCtx} {x : Nat} {P goal p q : Expr} (hf : Γ.fresh x = true)
    (hP : HasType T Γ P propE) (hx : goal.hasFVarId x = false) (hc : goal.bvarRange = 0)
    (hq : HasType T (.cdecl x P :: Γ) q goal) (hp : HasType T Γ p P) :
    HasType T Γ (.app (.lam P (Expr.abstractAt x 0 q)) p) goal := by
  have h := HasType.app (HasType.lam hf hP hq) hp
  rwa [Expr.abstractAt_of_not_hasFVarId goal x 0 hx, Expr.inst1, Expr.instAt_of_range_le goal 0 p (by omega)] at h

/-! ## Valuations from carriers

HOL types are inhabited, so a valuation must give a value at every type. `Carriers` gives the type
variables and operators with a witness in each, and values for the names a theory speaks of; every other
name takes the witness of its type. -/

structure Carriers where
  tv : String → Expr
  /-- An element of `tv s`. -/
  tw : String → Expr
  op : OTName → TyProv → Nat → Expr
  /-- A function giving an element of `op n p k` at every `k` types. -/
  ow : OTName → TyProv → Nat → Expr
  cn : OTName → CProv → HolType → Option Expr
  fv : OTName → HolType → Option Expr

/-- `∀ P : Prop, P`. -/
def falseE : Expr := .forallE propE (.bvar 0)

theorem clean_false (b : Nat) : Clean b falseE := ⟨rfl, fun _ _ => rfl⟩

theorem falseE_hasType (T : TCtx) (Γ : LCtx) : HasType T Γ falseE propE := by
  obtain ⟨x, _, hf⟩ := exists_fresh Γ 0
  have h := HasType.forallE hf (HasType.sort (T := T) (u := .zero) (by rfl))
    (HasType.fvar (T := T) (find_push Γ x propE))
  simp only [Expr.abstractAt, ↓reduceIte] at h
  exact .conv h (.sortEq (by decide) (by rfl) (.sort (by rfl)))

namespace Carriers

/-- The types of the valuation, with nothing yet for the terms. -/
def tys (A : Carriers) : Val := ⟨A.tv, A.op, fun _ _ _ => propE, fun _ _ => propE⟩

/-- A witness of each type. -/
def wit (A : Carriers) : HolType → Expr
  | .mk _ (.var s) => A.tw s
  | .mk _ (.op name prov args) =>
    match prov, args with
    | .undef, [] => if name = boolName then falseE else A.ow name .undef 0
    | .undef, [a, b] =>
      if name = arrowName then .lam (trTy A.tys a) (A.wit b)
      else .app (.app (A.ow name .undef 2) (trTy A.tys a)) (trTy A.tys b)
    | p, args => (trTyList A.tys args).foldl Expr.app (A.ow name p args.length)

def val (A : Carriers) : Val where
  tv := A.tv
  op := A.op
  cn n p ty := (A.cn n p ty).getD (A.wit ty)
  fv n ty := (A.fv n ty).getD (A.wit ty)

structure Ok (A : Carriers) (T : TCtx) (b : Nat) (Γ : LCtx) : Prop where
  tvC : ∀ s, Clean b (A.tv s)
  twC : ∀ s, Clean b (A.tw s)
  opC : ∀ n p k, Clean b (A.op n p k)
  owC : ∀ n p k, Clean b (A.ow n p k)
  cnC : ∀ n p ty e, A.cn n p ty = some e → Clean b e
  fvC : ∀ n ty e, A.fv n ty = some e → Clean b e
  tvT : ∀ s Γ', Ext Γ Γ' → HasType T Γ' (A.tv s) typeE
  twT : ∀ s Γ', Ext Γ Γ' → HasType T Γ' (A.tw s) (A.tv s)
  opT : ∀ n p k Γ', Ext Γ Γ' → HasType T Γ' (A.op n p k) (tyOpKind k)
  owT : ∀ n p (as : List Expr) Γ', Ext Γ Γ' → (∀ a ∈ as, Clean b a) → (∀ a ∈ as, HasType T Γ' a typeE) →
    HasType T Γ' (as.foldl Expr.app (A.ow n p as.length)) (as.foldl Expr.app (A.op n p as.length))
  cnT : ∀ n p ty e, A.cn n p ty = some e → ∀ Γ', Ext Γ Γ' → HasType T Γ' e (trTy A.tys ty)
  fvT : ∀ n ty e, A.fv n ty = some e → ∀ Γ', Ext Γ Γ' → HasType T Γ' e (trTy A.tys ty)

theorem trTyList_length (V : Val) : (ts : List HolType) → (trTyList V ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [trTyList, trTyList_length V ts]

section
variable {A : Carriers} {T : TCtx} {b : Nat} {Γ : LCtx} (hA : A.Ok T b Γ)
include hA

theorem clean_wit : (t : HolType) → Clean b (A.wit t)
  | .mk _ (.var s) => by simpa only [wit] using hA.twC s
  | .mk _ (.op name prov args) => by
    have hc : ∀ t, Clean b (trTy A.tys t) := clean_trTy hA.tvC hA.opC
    unfold wit
    split
    · split
      · exact clean_false b
      · exact hA.owC _ _ _
    · next a c =>
      split
      · have h1 := hc a
        have h2 := clean_wit c
        exact ⟨by simp [Expr.bvarRange, h1.1, h2.1], fun x hx => by simp [Expr.hasFVarId, h1.2 x hx, h2.2 x hx]⟩
      · exact clean_app (clean_app (hA.owC _ _ _) (hc a)) (hc c)
    · exact clean_foldl _ _ (hA.owC _ _ _) (clean_trTyList hA.tvC hA.opC _)

theorem tysOk : A.tys.TyOk T b Γ := ⟨hA.tvC, hA.opC, hA.tvT, hA.opT⟩

theorem wit_hasType : (t : HolType) → ∀ Γ', Ext Γ Γ' → HasType T Γ' (A.wit t) (trTy A.tys t)
  | .mk _ (.var s), Γ', hΓ => by simpa only [wit, trTy, tys] using hA.twT s Γ' hΓ
  | .mk _ (.op name prov args), Γ', hΓ => by
    have hc : ∀ t, Clean b (trTy A.tys t) := clean_trTy hA.tvC hA.opC
    have hty : ∀ t Γ₂, Ext Γ Γ₂ → HasType T Γ₂ (trTy A.tys t) typeE := fun t Γ₂ h₂ =>
      trTy_hasType' t ((tysOk hA).mono h₂)
    unfold wit
    split
    · simp only [trTy, trTyList, tyNode]
      split
      · exact falseE_hasType T Γ'
      · exact hA.owT _ _ [] Γ' hΓ (by simp) (by simp)
    · next a c =>
      simp only [trTy, trTyList, tyNode]
      split
      · obtain ⟨x, hx, hf⟩ := exists_fresh Γ' b
        have h := HasType.lam hf (hty a Γ' hΓ) (wit_hasType c _ (hΓ.trans (Ext.push hf _)))
        rwa [(clean_wit hA c).abst hx, (hc c).abst hx] at h
      · refine hA.owT _ _ [trTy A.tys a, trTy A.tys c] Γ' hΓ ?_ ?_
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hc a
          · exact hc c
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hty a Γ' hΓ
          · exact hty c Γ' hΓ
    · next h0 h2 =>
      have hn : tyNode A.tys name prov (trTyList A.tys args) =
          (trTyList A.tys args).foldl Expr.app (A.op name prov (trTyList A.tys args).length) := by
        unfold tyNode
        split
        · next e => cases args with
          | nil => exact (h0 rfl rfl).elim
          | cons _ _ => simp [trTyList] at e
        · next e =>
          rcases args with _ | ⟨a, _ | ⟨c, _ | ⟨_, _⟩⟩⟩
          · simp [trTyList] at e
          · simp [trTyList] at e
          · exact (h2 a c rfl rfl).elim
          · simp [trTyList] at e
        · rfl
      simp only [trTy]
      rw [hn, ← trTyList_length A.tys args]
      exact hA.owT _ _ _ Γ' hΓ (clean_trTyList hA.tvC hA.opC args)
        (trTyList_hasType' args ((tysOk hA).mono hΓ))

/-- Carriers give a valuation. -/
theorem val_ok : A.val.Ok T b Γ where
  toTyOk := ⟨hA.tvC, hA.opC, hA.tvT, hA.opT⟩
  cnC n p ty := by
    simp only [val]
    cases h : A.cn n p ty with
    | none => exact clean_wit hA ty
    | some e => exact hA.cnC _ _ _ _ h
  fvC n ty := by
    simp only [val]
    cases h : A.fv n ty with
    | none => exact clean_wit hA ty
    | some e => exact hA.fvC _ _ _ h
  cnT n p ty Γ' hΓ := by
    rw [trTy_congr (V := A.val) (V' := A.tys) rfl rfl]
    simp only [val]
    cases h : A.cn n p ty with
    | none => exact wit_hasType hA ty Γ' hΓ
    | some e => exact hA.cnT _ _ _ _ h Γ' hΓ
  fvT n ty Γ' hΓ := by
    rw [trTy_congr (V := A.val) (V' := A.tys) rfl rfl]
    simp only [val]
    cases h : A.fv n ty with
    | none => exact wit_hasType hA ty Γ' hΓ
    | some e => exact hA.fvT _ _ _ h Γ' hΓ

end

/-! ### The carriers `Prop` -/

/-- `fun (_ … _ : Type) => e`. -/
def lams (e : Expr) : Nat → Expr
  | 0 => e
  | n + 1 => .lam typeE (lams e n)

theorem clean_lams {b : Nat} {e : Expr} (h : Clean b e) : ∀ n, Clean b (lams e n)
  | 0 => h
  | n + 1 => by
    have := clean_lams h n
    exact ⟨by simp [lams, Expr.bvarRange, this.1], fun x hx => by simp [lams, Expr.hasFVarId, this.2 x hx]⟩

private theorem clean_tyOpKind (b : Nat) : ∀ n, Clean b (tyOpKind n)
  | 0 => ⟨rfl, fun _ _ => rfl⟩
  | n + 1 => clean_pi ⟨rfl, fun _ _ => rfl⟩ (clean_tyOpKind b n)

theorem lams_hasType {T : TCtx} : ∀ (n : Nat) (Γ : LCtx), HasType T Γ (lams propE n) (tyOpKind n)
  | 0, _ => .sort rfl
  | n + 1, Γ => by
    obtain ⟨x, _, hf⟩ := exists_fresh Γ 0
    have h := HasType.lam hf (HasType.sort (T := T) (u := .succ .zero) (by rfl)) (lams_hasType n _)
    rwa [(clean_lams (clean_prop 0) n).abst (Nat.zero_le x), (clean_tyOpKind 0 n).abst (Nat.zero_le x)] at h

/-- Constant type operators applied to types compute to `Prop`. -/
theorem lams_defEq {T : TCtx} {Γ : LCtx} : (as : List Expr) → (f : Expr) → DefEq T Γ f (lams propE as.length) (tyOpKind as.length) →
    (∀ a ∈ as, HasType T Γ a typeE) → DefEq T Γ (as.foldl Expr.app f) propE typeE
  | [], _, hf, _ => hf
  | a :: as, f, hf, h => by
    have ha := h a List.mem_cons_self
    have hc := DefEq.congApp hf (.refl ha)
    have hb := DefEq.beta (T := T) (Γ := Γ) (A := typeE) (b := lams propE as.length) (lams_hasType (as.length + 1) Γ) ha
    simp only [Expr.inst1, (clean_tyOpKind 0 as.length).inst, (clean_lams (clean_prop 0) as.length).inst] at hb hc
    exact lams_defEq as _ (.trans hc hb) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The carrier of every type variable and type operator is `Prop`, and no name has a chosen value. -/
def props : Carriers where
  tv _ := propE
  tw _ := falseE
  op _ _ k := lams propE k
  ow _ _ k := lams falseE k
  cn _ _ _ := none
  fv _ _ := none

/-- `Type → … → Type → Prop`. -/
def predKind : Nat → Expr
  | 0 => propE
  | n + 1 => .forallE typeE (predKind n)

private theorem clean_predKind (b : Nat) : ∀ n, Clean b (predKind n)
  | 0 => clean_prop b
  | n + 1 => clean_pi ⟨rfl, fun _ _ => rfl⟩ (clean_predKind b n)

private theorem lams_false_hasType {T : TCtx} : ∀ (n : Nat) (Γ : LCtx), HasType T Γ (lams falseE n) (predKind n)
  | 0, Γ => falseE_hasType T Γ
  | n + 1, Γ => by
    obtain ⟨x, _, hf⟩ := exists_fresh Γ 0
    have h := HasType.lam hf (HasType.sort (T := T) (u := .succ .zero) (by rfl)) (lams_false_hasType n _)
    rwa [(clean_lams (clean_false 0) n).abst (Nat.zero_le x), (clean_predKind 0 n).abst (Nat.zero_le x)] at h

private theorem foldl_pred {T : TCtx} {Γ : LCtx} : (as : List Expr) → (f : Expr) →
    HasType T Γ f (predKind as.length) → (∀ a ∈ as, HasType T Γ a typeE) →
    HasType T Γ (as.foldl Expr.app f) propE
  | [], _, hf, _ => hf
  | a :: as, f, hf, h => by
    have h1 := HasType.app hf (h a List.mem_cons_self)
    rw [Expr.inst1, (clean_predKind 0 as.length).inst] at h1
    exact foldl_pred as _ h1 fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- `props` is a carrier family in every environment, so valuations exist. -/
theorem props_ok (T : TCtx) (Γ : LCtx) : props.Ok T 0 Γ where
  tvC _ := clean_prop 0
  twC _ := clean_false 0
  opC _ _ k := clean_lams (clean_prop 0) k
  owC _ _ k := clean_lams (clean_false 0) k
  cnC _ _ _ _ h := by simp [props] at h
  fvC _ _ _ h := by simp [props] at h
  tvT _ _ _ := .sort rfl
  twT _ Γ' _ := falseE_hasType T Γ'
  opT _ _ k Γ' _ := lams_hasType k Γ'
  owT _ _ as Γ' _ _ h :=
    .conv (foldl_pred as _ (lams_false_hasType as.length Γ') h)
      (.symm (lams_defEq as _ (.refl (lams_hasType as.length Γ')) h))
  cnT _ _ _ _ h := by simp [props] at h
  fvT _ _ _ h := by simp [props] at h

end Carriers

/-! ## An environment with the five facts -/

/-- The kit at `Eq` and five constants. -/
def constKit (e r m c x p : Nat) : Kit :=
  ⟨.const e [], .const r [], .const m [], .const c [], .const x [], .const p []⟩

/-- A constant without universe parameters has its declared type. -/
theorem const_hasType {T : TCtx} {n : Nat} {ci : ConstInfo} (h : T.env.find? n = some ci) (hp : ci.lparams = [])
    (hl : ci.type.instLevels [] [] = ci.type) (Γ : LCtx) : HasType T Γ (.const n []) ci.type := by
  have := HasType.const (T := T) (Γ := Γ) (us := []) h (by rw [hp]; rfl) rfl
  rwa [hp, hl] at this

/-- Six constants declared at the types of `Kit` give the facts. -/
theorem constKit_ok {T : TCtx} {e r m c x p : Nat} {ke kr km kc kx kp : ConstKind}
    (he : T.env.find? e = some ⟨e, [], Kit.eqTy, ke⟩)
    (hr : T.env.find? r = some ⟨r, [], (constKit e r m c x p).reflTy, kr⟩)
    (hm : T.env.find? m = some ⟨m, [], (constKit e r m c x p).mpTy, km⟩)
    (hc : T.env.find? c = some ⟨c, [], (constKit e r m c x p).congrTy, kc⟩)
    (hx : T.env.find? x = some ⟨x, [], (constKit e r m c x p).extTy, kx⟩)
    (hp : T.env.find? p = some ⟨p, [], (constKit e r m c x p).pextTy, kp⟩) :
    (constKit e r m c x p).Ok T where
  range := rfl
  fvars _ := rfl
  eq := const_hasType he rfl rfl
  refl := const_hasType hr rfl rfl
  mp := const_hasType hm rfl rfl
  congr := const_hasType hc rfl rfl
  ext := const_hasType hx rfl rfl
  pext := const_hasType hp rfl rfl

/-- The six statements, declared and nothing else. -/
def eqEnv : Env :=
  let K := constKit 1 2 3 4 5 6
  let thm := fun n ty => (⟨n, [], ty, .thm (.bvar 0)⟩ : ConstInfo)
  ⟨[thm 1 Kit.eqTy, thm 2 K.reflTy, thm 3 K.mpTy, thm 4 K.congrTy, thm 5 K.extTy, thm 6 K.pextTy], none⟩

theorem eqEnv_ok : (constKit 1 2 3 4 5 6).Ok ⟨eqEnv, []⟩ := constKit_ok rfl rfl rfl rfl rfl rfl

/-- **Every theorem of pure HOL is a theorem of the Lean kernel**, in the environment of the six statements. -/
theorem pure_hol_in_lean {hs : List Term} {c : Term} (d : Deriv [] hs c) :
    ∃ p, HasType ⟨eqEnv, []⟩ [] p (trSeq (constKit 1 2 3 4 5 6) Carriers.props.val hs c) :=
  deriv_to_lean_pure eqEnv_ok d (Carriers.val_ok (Carriers.props_ok _ _))

/-! The six statements hold in Lean. -/

example : (∀ (α : Type) (a : α), a = a) ∧ (∀ P Q : Prop, P = Q → P → Q) ∧
    (∀ (α β : Type) (f g : α → β) (x y : α), f = g → x = y → f x = g y) ∧
    (∀ (α β : Type) (f g : α → β), (∀ x, f x = g x) → f = g) ∧
    (∀ P Q : Prop, (P → Q) → (Q → P) → P = Q) :=
  ⟨fun _ _ => rfl, fun _ _ h p => h ▸ p, fun _ _ _ _ _ _ h h' => h ▸ h' ▸ rfl, fun _ _ _ _ h => funext h,
    fun _ _ h h' => propext ⟨h, h'⟩⟩

end PanZk.ZkHol.HolToLean

#assert_std_axioms
  PanZk.ZkHol.HolToLean.trTm_hasType
  PanZk.ZkHol.HolToLean.deriv_to_lean
  PanZk.ZkHol.HolToLean.deriv_to_lean_seq
  PanZk.ZkHol.HolToLean.discharge
  PanZk.ZkHol.HolToLean.Carriers.val_ok
  PanZk.ZkHol.HolToLean.pure_hol_in_lean
