/-
# PanZk.ZkLean.Teeth — falsifiers for the certificate-guided kernel

Each theorem pins one failure mode of a naive kernel. Fixtures are admitted through `checkDecl`
with certificates from the untrusted `Prover`; every concrete computation is checked by the
kernel (`decide` / `rfl`).

1. `twoProp_large_elim_refused`: a two-constructor proposition gets a `Prop`-only recursor for
   every admission certificate (so `TwoProp.rec` cannot build `true = false`).
2. `exists_proj_data_witness_refused`: no typing certificate types `.proj Exists 0 h`.
3. `dependent_let_zeta_accepted`: `let x : Nat := 1; (rfl : x = 1)` is admitted, through the
   `ldecl` of `x`; the same step under a `cdecl` is refused.
4. `hidden_def_negative_occurrence_refused`: `Bad : Type` with `mk : Hide Bad → Bad`, where
   `Hide X := X → False`, is refused for every certificate (every number of unfolding steps).
5. `level_assoc_absorb_accepted`: `Sort (max u (max (u+1) w)) ≡ Sort (max (u+1) w)` for all
   `u`, `w`.
6. `bvarRange_nonzero_cutoff_sound`: `bvarRange e ≤ k` makes substitution at cutoff `k` the
   identity, a 1-bit flag cannot license that bypass at a nonzero cutoff, a 32-bit handle above
   `2¹⁶` survives packing, and an out-of-range `bvarRange` is refused rather than truncated.
7. `sorry_or_dangling_fvar_refused`: a declaration using an undeclared constant (`sorryAx`) or a
   dangling free variable is refused for every certificate.
-/
import PanZk.ZkLean.TypeCheckCert

namespace PanZk.ZkLean.Teeth

open PanZk.ZkLean

set_option autoImplicit false

/-! ## Fixtures -/

def u0 : Level := .param 0
def natT : Expr := .const 1 []
def propS : Expr := .sort .zero
def typeS : Expr := .sort (.succ .zero)

/-- `inductive False : Prop`. -/
def falseBlk : IndBlock := ⟨[], 0, [⟨20, propS, [], 21⟩]⟩
/-- `inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a`. -/
def eqBlk : IndBlock :=
  ⟨[0], 2, [⟨10, .forallE (.sort u0) (.forallE (.bvar 0) (.forallE (.bvar 1) propS)),
    [(11, .forallE (.sort u0) (.forallE (.bvar 0)
      (Expr.mkApps (.const 10 [u0]) [.bvar 1, .bvar 0, .bvar 0])))], 12⟩]⟩
/-- `inductive Nat : Type | zero | succ (n : Nat)`. -/
def natBlk : IndBlock := ⟨[], 0, [⟨1, typeS, [(2, natT), (3, .forallE natT natT)], 4⟩]⟩
/-- `inductive Exists.{u} {α : Sort u} (p : α → Prop) : Prop | intro (w : α) (h : p w)`. -/
def exBlk : IndBlock :=
  ⟨[0], 2, [⟨30, .forallE (.sort u0) (.forallE (.forallE (.bvar 0) propS) propS),
    [(31, .forallE (.sort u0) (.forallE (.forallE (.bvar 0) propS)
      (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0))
        (Expr.mkApps (.const 30 [u0]) [.bvar 3, .bvar 2])))))], 32⟩]⟩
/-- `inductive TwoProp : Prop | a | b`. -/
def twoBlk : IndBlock := ⟨[], 0, [⟨40, propS, [(41, .const 40 []), (42, .const 40 [])], 43⟩]⟩
/-- `def Hide (X : Type) : Prop := X → False`. -/
def hideTy : Expr := .forallE typeS propS
def hideVal : Expr := .lam typeS (.forallE (.bvar 0) (.const 20 []))
/-- `inductive Bad : Type | mk : Hide Bad → Bad`. -/
def hideBad : Expr := .app (.const 50 []) (.const 60 [])
def ctBad : Expr := .forallE hideBad (.const 60 [])
def badBlk : IndBlock := ⟨[], 0, [⟨60, typeS, [(61, ctBad)], 62⟩]⟩

def fuel : Nat := 40

def addInd (env : Env) (b : IndBlock) : Env :=
  match Prover.indC env fuel b (Prover.noSteps b) with
  | some c => (checkDecl env (.induct b) (.ind c)).getD env
  | none => env

def addVal (env : Env) (n : Nat) (ty v : Expr) : Env :=
  match Prover.valueC env [] fuel ty v with
  | some c => (checkDecl env (.defn n [] ty v) (.val c)).getD env
  | none => env

/-- `False`, `Eq`, `Nat` (with literals), `Exists`, `TwoProp`, `Hide`. -/
def E : Env :=
  let e := addInd (addInd (addInd Env.empty falseBlk) eqBlk) natBlk
  let e := (checkDecl e (.natLits 1 2 3) .none).getD e
  addVal (addInd (addInd e exBlk) twoBlk) 50 hideTy hideVal

/-- The environment before `TwoProp`. -/
def E5 : Env :=
  let e := addInd (addInd (addInd Env.empty falseBlk) eqBlk) natBlk
  addInd ((checkDecl e (.natLits 1 2 3) .none).getD e) exBlk

/-- Every fixture was admitted (none was skipped by `getD`). -/
theorem fixtures_admitted :
    [1, 2, 3, 4, 10, 11, 12, 20, 21, 30, 31, 32, 40, 41, 42, 43, 50].all E.contains = true ∧
      E.natIds = some (1, 2, 3) := by decide +kernel

-- Facts about `E` are decided by the kernel; unification never needs to run the checker.
attribute [local irreducible] E E5

theorem mem_contains (env : Env) (ci : ConstInfo) (h : ci ∈ env.consts) :
    env.contains ci.name = true := by
  simp only [Env.contains, Env.find?, Option.isSome_iff_exists]
  have : (env.consts.find? (fun c => c.name == ci.name)).isSome := by
    rw [List.find?_isSome]; exact ⟨ci, h, by simp⟩
  exact Option.isSome_iff_exists.1 this

/-! ## 1. `TwoProp` eliminates only into `Prop` -/

theorem twoProp_smallOnly (c : IndCert) : smallOnlyOf twoBlk c = true := by
  cases c with
  | mk steps fl => cases fl with
    | nil => rfl
    | cons ls _ => rfl

theorem twoProp_large_elim_refused (c : IndDeclCert) (env' : Env)
    (h : checkDecl E5 (.induct twoBlk) (.ind c) = some env') :
    ∀ ci ∈ env'.consts, ∀ ri : RecInfo, ci.kind = .recursor ri → ci.name = 43 →
      ri.largeElim = false ∧ ci.lparams = [] := by
  obtain ⟨es, _, rfl, hguard⟩ := checkDecl_induct _ _ _ _ h
  intro ci hci ri hk hn
  simp only [List.mem_append] at hci
  rcases hci with hci | hci
  · obtain ⟨h1, h2⟩ := hguard ci hci ri hk
    rw [twoProp_smallOnly] at h1 h2
    exact ⟨h1, h2 rfl⟩
  · have := mem_contains E5 ci hci
    rw [hn] at this
    exact absurd this (by decide +kernel)

/-- In the admitted environment `TwoProp.rec`'s motive is `TwoProp → Prop`. -/
theorem twoProp_rec_motive_prop :
    (E.recInfo? 43).map (fun p => (p.1, p.2.largeElim)) = some ([], false) ∧
      (E.find? 43).map (fun ci => match ci.type with
        | .forallE m _ => m
        | _ => .bvar 0) = some (.forallE (.const 40 []) propS) := by decide +kernel

/-! ## 2. No data projection out of `Exists`

A projection can enter a derivation at the projection rule, or inside a term that computation
copies: an instantiated body, an unfolded definition, a recursor rule. So the refusal is an
invariant of the whole judgement: over `E`, in a context without projections out of `Exists`,
no derivable term, side of an equation or type contains one. -/

/-- `e` contains no projection out of `Exists`. -/
def noExProj : Expr → Bool
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a | .lam f a | .forallE f a => noExProj f && noExProj a
  | .letE t v b => noExProj t && noExProj v && noExProj b
  | .proj s _ e => s != 30 && noExProj e

theorem noExProj_liftLoose : ∀ (e : Expr) (c d : Nat), noExProj e = true → noExProj (Expr.liftLoose c d e) = true
  | .bvar i, c, d, _ => by simp only [Expr.liftLoose]; split <;> rfl
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, d, h | .lam f a, c, d, h | .forallE f a, c, d, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.liftLoose, noExProj, noExProj_liftLoose f _ d h.1, noExProj_liftLoose a _ d h.2]
  | .letE t v b, c, d, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.liftLoose, noExProj, noExProj_liftLoose t c d h.1.1, noExProj_liftLoose v c d h.1.2,
      noExProj_liftLoose b (c + 1) d h.2]
  | .proj s i e, c, d, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simpa [Expr.liftLoose, noExProj, noExProj_liftLoose e c d h.2] using h.1

theorem noExProj_instAt : ∀ (e : Expr) (k : Nat) (v : Expr), noExProj v = true → noExProj e = true →
    noExProj (Expr.instAt k v e) = true
  | .bvar i, k, v, hv, _ => by
    simp only [Expr.instAt]
    repeat' split
    all_goals first | rfl | exact noExProj_liftLoose v 0 k hv
  | .fvar _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, v, hv, h | .lam f a, k, v, hv, h | .forallE f a, k, v, hv, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.instAt, noExProj, noExProj_instAt f _ v hv h.1, noExProj_instAt a _ v hv h.2]
  | .letE t x b, k, v, hv, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.instAt, noExProj, noExProj_instAt t k v hv h.1.1, noExProj_instAt x k v hv h.1.2,
      noExProj_instAt b (k + 1) v hv h.2]
  | .proj s i e, k, v, hv, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simpa [Expr.instAt, noExProj, noExProj_instAt e k v hv h.2] using h.1

theorem noExProj_abstractAt : ∀ (e : Expr) (x k : Nat), noExProj e = true →
    noExProj (Expr.abstractAt x k e) = true
  | .fvar y, x, k, _ => by simp only [Expr.abstractAt]; split <;> rfl
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, x, k, h | .lam f a, x, k, h | .forallE f a, x, k, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.abstractAt, noExProj, noExProj_abstractAt f x _ h.1, noExProj_abstractAt a x _ h.2]
  | .letE t v b, x, k, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simp [Expr.abstractAt, noExProj, noExProj_abstractAt t x k h.1.1, noExProj_abstractAt v x k h.1.2,
      noExProj_abstractAt b x (k + 1) h.2]
  | .proj s i e, x, k, h => by
    simp only [noExProj, Bool.and_eq_true] at h
    simpa [Expr.abstractAt, noExProj, noExProj_abstractAt e x k h.2] using h.1

theorem noExProj_instLevels (ps : List Nat) (us : List Level) : ∀ e : Expr,
    noExProj (e.instLevels ps us) = noExProj e
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a | .lam f a | .forallE f a => by
    simp [Expr.instLevels, noExProj, noExProj_instLevels ps us f, noExProj_instLevels ps us a]
  | .letE t v b => by
    simp [Expr.instLevels, noExProj, noExProj_instLevels ps us t, noExProj_instLevels ps us v,
      noExProj_instLevels ps us b]
  | .proj s i e => by simp [Expr.instLevels, noExProj, noExProj_instLevels ps us e]

theorem noExProj_mkApps : ∀ (as : List Expr) (f : Expr),
    noExProj (Expr.mkApps f as) = (noExProj f && as.all noExProj)
  | [], f => by simp [Expr.mkApps]
  | a :: as, f => by simp [Expr.mkApps, noExProj_mkApps as, noExProj, Bool.and_assoc]

theorem exists_structInfo :
    E.structInfo? 30 = some (⟨2, 0, [31], [30], false, .zero, [false, true]⟩, 31) := by decide +kernel

theorem exists_ctor :
    E.find? 31 = some ⟨31, [0], .forallE (.sort u0) (.forallE (.forallE (.bvar 0) propS)
      (.forallE (.bvar 1) (.forallE (.app (.bvar 1) (.bvar 0))
        (Expr.mkApps (.const 30 [u0]) [.bvar 3, .bvar 2])))), .ctor 30 0 2 2⟩ := by decide +kernel

/-- No field of `Exists` has a projection type: field 0 is data, and field 1 depends on it. -/
theorem exists_projType_none (us : List Level) (params : List Expr) (e : Expr) (i : Nat) :
    projType E 30 us params e i = none := by
  unfold projType
  rw [exists_structInfo]
  simp only [exists_ctor]
  split
  · rename_i hc
    obtain ⟨_, hp⟩ := hc
    match params, hp with
    | [a, b], _ =>
      cases i with
      | zero => simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval]
      | succ i =>
        simp [instPis, Expr.instLevels, Expr.inst1, Expr.instAt, projWalk, Level.isNeverZero, Level.eval,
          Expr.bvarRange, Expr.mkApps]
  · rfl

/-- The declarations of `E` contain no projection out of `Exists`. -/
theorem E_clean :
    (E.consts.all fun ci => noExProj ci.type && match ci.kind with
      | .defn v => noExProj v
      | .recursor ri => ri.rules.all fun r => noExProj r.rhs
      | _ => true) = true := by decide +kernel

theorem find?_mem {c : Nat} {ci : ConstInfo} (h : E.find? c = some ci) : ci ∈ E.consts :=
  List.mem_of_find?_eq_some h

theorem E_clean_of {c : Nat} {ci : ConstInfo} (h : E.find? c = some ci) :
    noExProj ci.type = true ∧ (match ci.kind with
      | .defn v => noExProj v
      | .recursor ri => ri.rules.all fun r => noExProj r.rhs
      | _ => true) = true := by
  have := List.all_eq_true.1 E_clean ci (find?_mem h)
  simpa only [Bool.and_eq_true] using this

theorem defnVal_clean {c : Nat} {lps : List Nat} {v : Expr} (h : E.defnVal? c = some (lps, v)) :
    noExProj v = true := by
  unfold Env.defnVal? at h
  split at h
  · rename_i heq
    have := (E_clean_of heq).2
    cases h; exact this
  · contradiction

theorem recInfo_clean {r : Nat} {lps : List Nat} {ri : RecInfo} (h : E.recInfo? r = some (lps, ri)) :
    ∀ rr ∈ ri.rules, noExProj rr.rhs = true := by
  unfold Env.recInfo? at h
  split at h
  · rename_i heq
    have := (E_clean_of heq).2
    cases h; exact List.all_eq_true.1 this
  · contradiction

theorem instPis_clean : ∀ (as : List Expr) (t t' : Expr), as.all noExProj = true → noExProj t = true →
    instPis as t = some t' → noExProj t' = true
  | [], t, t', _, ht, h => by cases h; exact ht
  | a :: as, .forallE A b, t', ha, ht, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [noExProj, Bool.and_eq_true] at ht
    exact instPis_clean as _ t' ha.2 (noExProj_instAt b 0 a ha.1 ht.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by
    simp [instPis] at h

theorem projWalk_clean (s : Nat) (e : Expr) (mp : Bool) (fp : List Bool) (hs : s ≠ 30)
    (he : noExProj e = true) : ∀ (i j : Nat) (t F : Expr), noExProj t = true →
    projWalk s e mp fp i j t = some F → noExProj F = true
  | 0, j, .forallE A b, F, ht, h => by
    simp only [noExProj, Bool.and_eq_true] at ht
    simp only [projWalk] at h
    split at h
    · contradiction
    · cases h; exact ht.1
  | i + 1, j, .forallE A b, F, ht, h => by
    simp only [noExProj, Bool.and_eq_true] at ht
    simp only [projWalk] at h
    split at h
    · contradiction
    · exact projWalk_clean s e mp fp hs he i (j + 1) _ F
        (noExProj_instAt b 0 _ (by simp [noExProj, hs, he]) ht.2) h
  | 0, _, .bvar _, _, _, h | 0, _, .fvar _, _, _, h | 0, _, .sort _, _, _, h | 0, _, .const _ _, _, _, h
  | 0, _, .app _ _, _, _, h | 0, _, .lam _ _, _, _, h | 0, _, .letE _ _ _, _, _, h | 0, _, .lit _, _, _, h
  | 0, _, .proj _ _ _, _, _, h => by simp [projWalk] at h
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _, _, _, h
  | _ + 1, _, .letE _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [projWalk] at h

theorem projType_clean {s : Nat} {us : List Level} {params : List Expr} {e F : Expr} {i : Nat}
    (hp : params.all noExProj = true) (he : noExProj e = true)
    (h : projType E s us params e i = some F) : s ≠ 30 ∧ noExProj F = true := by
  have hs : s ≠ 30 := by
    intro h30; subst h30
    rw [exists_projType_none] at h; contradiction
  refine ⟨hs, ?_⟩
  unfold projType at h
  split at h
  · split at h
    · rename_i ci hci
      split at h
      · split at h
        · rename_i t ht
          exact projWalk_clean s e _ _ hs he i 0 t F
            (instPis_clean params _ t hp (by rw [noExProj_instLevels]; exact (E_clean_of hci).1) ht) h
        · contradiction
      · contradiction
    · contradiction
  · contradiction

/-- A local declaration without projections out of `Exists`. -/
def declClean : LDecl → Bool
  | .cdecl _ A => noExProj A
  | .ldecl _ A v => noExProj A && noExProj v

theorem declClean_ty {d : LDecl} (h : declClean d = true) : noExProj d.ty = true := by
  cases d with
  | cdecl => exact h
  | ldecl => simp only [declClean, Bool.and_eq_true] at h; exact h.1

theorem ctx_find_clean {Γ : LCtx} (hΓ : List.all Γ declClean = true) {x : Nat} {d : LDecl}
    (h : Γ.find? x = some d) : declClean d = true :=
  List.all_eq_true.1 hΓ d (List.mem_of_find?_eq_some h)

theorem hasType_clean {lps : List Nat} {Γ : LCtx} {e A : Expr} (h : HasType ⟨E, lps⟩ Γ e A) :
    List.all Γ declClean = true → noExProj e = true ∧ noExProj A = true := by
  induction h using HasType.rec
    (motive_1 := fun Γ a b A _ => List.all Γ declClean = true →
      noExProj a = true ∧ noExProj b = true ∧ noExProj A = true) with
  | refl _ ih => rename_i hΓ; exact ⟨(ih hΓ).1, ih hΓ⟩
  | symm _ ih => rename_i hΓ; exact ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih₁ ih₂ => rename_i hΓ; exact ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | convType _ _ ih ihA => rename_i hΓ; exact ⟨(ih hΓ).1, (ih hΓ).2.1, (ihA hΓ).2.1⟩
  | beta _ _ ihf iha =>
    rename_i hΓ
    have h1 := ihf hΓ
    have h2 := (iha hΓ).1
    simp only [noExProj, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1, h2⟩, noExProj_instAt _ _ _ h2 h1.1.2, noExProj_instAt _ _ _ h2 h1.2.2⟩
  | delta hd _ _ ih =>
    rename_i hΓ
    exact ⟨(ih hΓ).1, by rw [noExProj_instLevels]; exact defnVal_clean hd, (ih hΓ).2⟩
  | zetaLet _ ih =>
    rename_i hΓ
    have h1 := ih hΓ
    refine ⟨h1.1, ?_, h1.2⟩
    simp only [noExProj, Bool.and_eq_true] at h1
    exact noExProj_instAt _ _ _ h1.1.1.2 h1.1.2
  | zetaFVar hx =>
    rename_i hΓ
    have := ctx_find_clean hΓ hx
    simp only [declClean, Bool.and_eq_true] at this
    exact ⟨rfl, this.2, this.1⟩
  | iota hr hrule _ _ _ _ ih =>
    rename_i hΓ
    have h1 := ih hΓ
    refine ⟨h1.1, ?_, h1.2⟩
    have hrhs := recInfo_clean hr _ (List.mem_of_find?_eq_some hrule)
    simp only [noExProj_mkApps, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h1
    simp only [noExProj_mkApps, List.all_append, Bool.and_eq_true, noExProj_instLevels]
    refine ⟨hrhs, ⟨?_, ?_⟩, h1.1.2.2⟩
    · exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 h1.1.2.1.1 x (List.mem_of_mem_take hx)
    · exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 h1.1.2.1.2.2 x (List.mem_of_mem_drop hx)
  | projStruct _ hf _ ih =>
    rename_i hΓ
    have h1 := ih hΓ
    refine ⟨h1.1, ?_, h1.2⟩
    simp only [noExProj, noExProj_mkApps, Bool.and_eq_true] at h1
    exact List.all_eq_true.1 h1.1.2.2 _ (List.mem_of_getElem? hf)
  | natLitSucc _ _ ih => rename_i hΓ; exact ⟨rfl, rfl, (ih hΓ).2⟩
  | natLitZero _ _ ih => rename_i hΓ; exact ⟨rfl, rfl, (ih hΓ).2⟩
  | sortEq _ _ _ ih => rename_i hΓ; exact ⟨rfl, rfl, (ih hΓ).2⟩
  | constLevels _ _ _ ih => rename_i hΓ; exact ⟨rfl, rfl, (ih hΓ).2⟩
  | congApp _ _ ihf iha =>
    rename_i hΓ
    have h1 := ihf hΓ
    have h2 := iha hΓ
    simp only [noExProj, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, noExProj_instAt _ _ _ h2.1 h1.2.2.2⟩
  | congLam _ _ _ ihA ihb =>
    rename_i hΓ
    have h1 := ihA hΓ
    have h2 := ihb (by simp [declClean, h1.1, hΓ])
    simp only [noExProj, Bool.and_eq_true]
    exact ⟨⟨h1.1, noExProj_abstractAt _ _ _ h2.1⟩, ⟨h1.2.1, noExProj_abstractAt _ _ _ h2.2.1⟩,
      ⟨h1.1, noExProj_abstractAt _ _ _ h2.2.2⟩⟩
  | congForall _ _ _ ihA ihb =>
    rename_i hΓ
    have h1 := ihA hΓ
    have h2 := ihb (by simp [declClean, h1.1, hΓ])
    simp only [noExProj, Bool.and_eq_true]
    exact ⟨⟨h1.1, noExProj_abstractAt _ _ _ h2.1⟩, ⟨h1.2.1, noExProj_abstractAt _ _ _ h2.2.1⟩, trivial⟩
  | congProj _ hF ih =>
    rename_i hΓ
    have h1 := ih hΓ
    simp only [noExProj_mkApps, Bool.and_eq_true] at h1
    obtain ⟨hs, hFc⟩ := projType_clean h1.2.2.2 h1.1 hF
    simp [noExProj, hs, h1.1, h1.2.1, hFc]
  | etaLam _ ih =>
    rename_i hΓ
    have h1 := ih hΓ
    simp only [noExProj, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.2.1, noExProj_liftLoose _ _ _ h1.1, trivial⟩, h1.1, h1.2⟩
  | proofIrrel _ _ _ ihP ihp ihq => rename_i hΓ; exact ⟨(ihp hΓ).1, (ihq hΓ).1, (ihP hΓ).1⟩
  | fvar hx => intro hΓ; exact ⟨rfl, declClean_ty (ctx_find_clean hΓ hx)⟩
  | sort _ => intro _; exact ⟨rfl, rfl⟩
  | const hc _ _ => intro _; exact ⟨rfl, by rw [noExProj_instLevels]; exact (E_clean_of hc).1⟩
  | app _ _ ihf iha =>
    intro hΓ
    have h1 := ihf hΓ
    have h2 := (iha hΓ).1
    simp only [noExProj, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1, h2⟩, noExProj_instAt _ _ _ h2 h1.2.2⟩
  | lam _ _ _ ihA ihb =>
    intro hΓ
    have h1 := (ihA hΓ).1
    have h2 := ihb (by simp [declClean, h1, hΓ])
    simp only [noExProj, Bool.and_eq_true]
    exact ⟨⟨h1, noExProj_abstractAt _ _ _ h2.1⟩, ⟨h1, noExProj_abstractAt _ _ _ h2.2⟩⟩
  | forallE _ _ _ ihA ihB =>
    intro hΓ
    have h1 := (ihA hΓ).1
    have h2 := ihB (by simp [declClean, h1, hΓ])
    simp only [noExProj, Bool.and_eq_true]
    exact ⟨⟨h1, noExProj_abstractAt _ _ _ h2.1⟩, trivial⟩
  | letE _ _ _ _ ihA ihv ihb =>
    intro hΓ
    have h1 := (ihA hΓ).1
    have h2 := (ihv hΓ).1
    have h3 := ihb (by simp [declClean, h1, h2, hΓ])
    simp only [noExProj, Bool.and_eq_true]
    exact ⟨⟨⟨h1, h2⟩, noExProj_abstractAt _ _ _ h3.1⟩,
      noExProj_instAt _ _ _ h2 (noExProj_abstractAt _ _ _ h3.2)⟩
  | lit _ => intro _; exact ⟨rfl, rfl⟩
  | proj _ hF ih =>
    intro hΓ
    have h1 := ih hΓ
    simp only [noExProj_mkApps, Bool.and_eq_true] at h1
    obtain ⟨hs, hFc⟩ := projType_clean h1.2.2 h1.1 hF
    simp [noExProj, hs, h1.1, hFc]
  | conv _ _ ihe ihA => intro hΓ; exact ⟨(ihe hΓ).1, (ihA hΓ).2.1⟩
  | ofDefEq _ ih => intro hΓ; exact (ih hΓ).2

/-- The witness of an `Exists` has no projection: no certificate types one, at any type. -/
theorem exists_proj_data_witness_refused (lps : List Nat) (c : TyCert) (i : Nat) (e F : Expr) :
    checkTy ⟨E, lps⟩ [] c ≠ some (.proj 30 i e, F) := by
  intro h
  have := (hasType_clean (checkTy_sound _ _ _ _ _ h) rfl).1
  simp [noExProj] at this

/-! ## 3. Dependent `let` -/

def eqApp (a b : Expr) : Expr := Expr.mkApps (.const 10 [.succ .zero]) [natT, a, b]
def one : Expr := .lit (.natVal 1)
/-- `let x : Nat := 1; let h : x = 1 := Eq.refl x; h`. -/
def letVal : Expr :=
  .letE natT one (.letE (eqApp (.bvar 0) one) (Expr.mkApps (.const 11 [.succ .zero]) [natT, .bvar 0]) (.bvar 0))
def letTy : Expr := eqApp one one
def letCert : ValCert := (Prover.valueC E [] fuel letTy letVal).getD default

theorem letCert_ok : (checkDecl E (.thm 70 [] letTy letVal) (.val letCert)).isSome = true := by
  decide +kernel

theorem dependent_let_zeta_accepted :
    (∃ env', checkDecl E (.thm 70 [] letTy letVal) (.val letCert) = some env') ∧
      HasType ⟨E, []⟩ [] letVal letTy ∧
      checkConv ⟨E, []⟩ [.ldecl 0 natT one] (.zetaFVar 0) = some (.fvar 0, one, natT) ∧
      checkConv ⟨E, []⟩ [.cdecl 0 natT] (.zetaFVar 0) = none := by
  obtain ⟨env', h⟩ := Option.isSome_iff_exists.1 letCert_ok
  have hs := checkDeclCert_sound _ _ _ _ h
  exact ⟨⟨env', h⟩, hs.2.1, by decide +kernel, by decide +kernel⟩

/-! ## 4. Strict positivity sees through definitions -/

def hide1 : Expr := .app (.lam typeS (.forallE (.bvar 0) (.const 20 []))) (.const 60 [])
def hide2 : Expr := .forallE (.const 60 []) (.const 20 [])

theorem whnf_hide2 : ∀ k, whnfN E k hide2 = hide2
  | 0 => rfl
  | _ + 1 => rfl

theorem whnf_hideBad : ∀ n, whnfN E n hideBad = hideBad ∨ whnfN E n hideBad = hide1 ∨
    whnfN E n hideBad = hide2
  | 0 => .inl rfl
  | 1 => .inr (.inl (by decide +kernel))
  | k + 2 => by
    have : whnfN E (k + 2) hideBad = whnfN E k hide2 := by
      show (match headStep E hideBad with
        | some e' => whnfN E (k + 1) e'
        | none => hideBad) = _
      rw [show headStep E hideBad = some hide1 by decide +kernel]
      show (match headStep E hide1 with
        | some e' => whnfN E k e'
        | none => hide1) = _
      rw [show headStep E hide1 = some hide2 by decide]
    exact .inr (.inr (this.trans (whnf_hide2 k)))

/-- Whatever the step counts, the field `Hide Bad` fails strict positivity. -/
theorem posField_hideBad (steps : List Nat) (fresh : Nat) (ys : List (Nat × Expr)) :
    posField E [60] [0] [] [] steps fresh ys hideBad = none := by
  cases steps with
  | nil => rfl
  | cons n rest =>
    simp only [posField]
    rcases whnf_hideBad n with h | h | h <;> rw [h] <;> rfl

theorem kindsOf_bad (sts : List (List Nat)) :
    kindsOf E [60] [0] [] [] [(0, hideBad)] sts 1 = none := by
  cases sts with
  | nil => rfl
  | cons st _ => simp only [kindsOf, posField_hideBad]; rfl

theorem analyzeCtor_bad (cst : List (List Nat)) :
    analyzeCtor E [60] [0] [] [] 0 cst 0 (61, ctBad) = none := by
  have h1 : Expr.openPis 0 0 ctBad = some ([], ctBad) := rfl
  have h2 : Expr.openPis (Expr.piArity ctBad) 0 ctBad = some ([(0, hideBad)], .const 60 []) := rfl
  simp [analyzeCtor, h1, h2, fvars, kindsOf_bad]

theorem analyzeTypes_bad (steps : List (List (List (List Nat)))) :
    analyzeTypes E [60] [0] [] [] badBlk.types [([], .succ .zero)] steps 0 0 = none := by
  cases steps with
  | nil => rfl
  | cons st sts =>
    cases st with
    | nil => rfl
    | cons cst _ => simp [badBlk, analyzeTypes, analyzeCtors, analyzeCtor_bad]

/-- No admission certificate makes `Bad` (through `Hide`) strictly positive. -/
theorem hidden_def_negative_occurrence_refused (c : IndCert) : synthBlock E badBlk c = none := by
  have h1 : Expr.openPis 0 0 typeS = some ([], typeS) := rfl
  have h2 : openTypes [] badBlk.types 0 = some ([([], .succ .zero)], 0) := rfl
  have h3 := analyzeTypes_bad c.steps
  simp only [badBlk] at h2 h3
  simp [synthBlock, analyzeBlock, badBlk, h1, h2, h3]

theorem hidden_def_negative_occurrence_refused_decl (c : IndDeclCert) :
    checkDecl E (.induct badBlk) (.ind c) = none := by
  simp only [checkDecl, hidden_def_negative_occurrence_refused]
  split <;> rfl

/-! ## 5. Level associativity and absorption -/

theorem level_assoc_absorb_accepted (T : TCtx) (Γ : LCtx) (u w : Level)
    (hu : u.paramsIn T.lps = true) (hw : w.paramsIn T.lps = true) :
    DefEq T Γ (.sort (.max u (.max (.succ u) w))) (.sort (.max (.succ u) w))
      (.sort (.succ (.max u (.max (.succ u) w)))) := by
  have h1 : (Level.max (.succ u) w).paramsIn T.lps = true := by
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at hu hw ⊢
    exact ⟨hu, hw⟩
  have h2 : (Level.max u (.max (.succ u) w)).paramsIn T.lps = true := by
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at hu h1 ⊢
    exact ⟨hu, h1⟩
  exact .sortEq (by simp [Level.assoc_absorb]) h1 (.sort h2)

/-- The procedure itself decides an instance with distinct parameters. -/
theorem level_assoc_absorb_decided :
    Level.equiv (.max (.param 0) (.max (.succ (.param 0)) (.param 1)))
      (.max (.succ (.param 0)) (.param 1)) = true ∧
    Level.equiv (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) = false ∧
    Level.leq (.param 0) (.imax (.param 1) (.param 0)) = true := by decide +kernel

/-! ## 6. `bvarRange` at nonzero cutoffs -/

/-- The 1-bit summary of a naive arena: "has a loose bound variable". -/
def oneBit (e : Expr) : Bool := decide (0 < e.bvarRange)

theorem bvarRange_nonzero_cutoff_sound :
    (∀ (e : Expr) (k : Nat) (v : Expr), e.bvarRange ≤ k →
      Expr.instAt k v e = e ∧ ∀ d, Expr.liftLoose k d e = e) ∧
    -- `bvar 0` and `bvar 1` share the bit; at cutoff 1 one is fixed and the other is not, so a
    -- bypass that only reads the bit must refuse `bvar 0` though its range licenses it
    (∀ bypass : Bool → Bool, (∀ e v, bypass (oneBit e) = true → Expr.instAt 1 v e = e) →
      bypass (oneBit (.bvar 0)) = false) ∧
    (Expr.bvar 0).bvarRange ≤ 1 ∧
    -- 32-bit handles: a child handle above `2¹⁶` is preserved by the row encoding
    (Row.pack 4 0 0 70000 70001 0).a = 70000 ∧ (Row.pack 4 0 0 70000 70001 0).b = 70001 ∧
    -- a range that does not fit 16 bits is refused, not truncated
    decodeExprRow [] [] (Row.pack 0 0 0 65535 0 0) = none := by
  refine ⟨fun e k v h => ⟨Expr.instAt_of_range_le e k v h, fun d => Expr.liftLoose_of_range_le e k d h⟩,
    fun bypass hb => ?_, by decide, ?_, ?_, by decide⟩
  · cases hbit : bypass (oneBit (.bvar 0)) with
    | false => rfl
    | true =>
      have h1 : oneBit (.bvar 1) = oneBit (.bvar 0) := rfl
      have := hb (.bvar 1) one (h1 ▸ hbit)
      simp [Expr.instAt, Expr.liftLoose, one] at this
  · exact (Row.unpack_pack 4 0 0 70000 70001 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2.2.2.1
  · exact (Row.unpack_pack 4 0 0 70000 70001 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2.2.2.2.1

/-! ## 7. Undeclared constants and dangling locals are refused -/

/-- `sorryAx` is not a constant of `E` (no environment has axioms). -/
def sorryAx : Nat := 999

theorem sorry_or_dangling_fvar_refused (n : Nat) (lps : List Nat) (ty : Expr) (c : ValCert) :
    checkDecl E (.thm n lps ty (.const sorryAx [])) (.val c) = none ∧
      checkDecl E (.defn n lps ty (.const sorryAx [])) (.val c) = none ∧
      checkDecl E (.thm n lps ty (.fvar 0)) (.val c) = none ∧
      checkDecl E (.defn n lps ty (.fvar 0)) (.val c) = none := by
  have hs : checkValue E n lps ty (.const sorryAx []) c = none :=
    checkValue_undeclared _ _ _ _ _ _ sorryAx (by simp [Expr.consts]) (by decide +kernel)
  have hf : checkValue E n lps ty (.fvar 0) c = none :=
    checkValue_dangling _ _ _ _ _ _ (.inr rfl)
  simp [checkDecl, hs, hf]

end PanZk.ZkLean.Teeth
