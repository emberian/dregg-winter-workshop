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
      E.natIds = some (1, 2, 3) := by decide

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
    exact absurd this (by decide)

/-- In the admitted environment `TwoProp.rec`'s motive is `TwoProp → Prop`. -/
theorem twoProp_rec_motive_prop :
    (E.recInfo? 43).map (fun p => (p.1, p.2.largeElim)) = some ([], false) ∧
      (E.find? 43).map (fun ci => match ci.type with
        | .forallE m _ => m
        | _ => .bvar 0) = some (.forallE (.const 40 []) propS) := by decide

/-! ## 2. No data projection out of `Exists` -/

theorem checkTy_proj_inv (T : TCtx) : ∀ (Γ : LCtx) (c : TyCert) (s i : Nat) (e F : Expr),
    checkTy T Γ c = some (.proj s i e, F) →
      ∃ us params F', projType T.env s us params e i = some F'
  | Γ, .fvar x, s, i, e, F, h => by
    simp only [checkTy] at h; split at h <;> (try split at h) <;> simp_all
  | Γ, .sort u, s, i, e, F, h => by
    simp only [checkTy] at h; split at h <;> simp_all
  | Γ, .const c us, s, i, e, F, h => by
    simp only [checkTy] at h; split at h <;> (try split at h) <;> simp_all
  | Γ, .lit n, s, i, e, F, h => by
    simp only [checkTy] at h; split at h <;> simp_all
  | Γ, .app cf cpi ca cdom, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · split at h
      · split at h <;> simp_all
      · contradiction
    · contradiction
  | Γ, .lam x cA cs cb, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    split at h
    · split at h <;> simp_all
    · contradiction
  | Γ, .forallE x cA cs cB cs₂, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · split at h <;> simp_all
    · contradiction
  | Γ, .letE x cA cs cv cvA cb, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · split at h <;> simp_all
    · contradiction
  | Γ, .proj s' i' ce cs, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · split at h
      · rename_i s'' us params _
        split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨F', hF, he⟩ := h
          simp only [Prod.mk.injEq, Expr.proj.injEq] at he
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := he
          exact ⟨us, params, F', hF⟩
        · contradiction
      · contradiction
    · contradiction
  | Γ, .conv c cc, s, i, e, F, h => by
    simp only [checkTy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p1, p2⟩, hp, _, _, h⟩ := h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact checkTy_proj_inv T Γ c s i _ _ hp
    · contradiction

theorem exists_structInfo :
    E.structInfo? 30 = some (⟨2, 0, [31], [30], false, .zero, [false, true]⟩, 31) := by decide

theorem exists_projType_none (us : List Level) (params : List Expr) (e : Expr) :
    projType E 30 us params e 0 = none := by
  unfold projType
  rw [exists_structInfo]
  simp only
  split
  · split
    · split
      · rename_i t _
        cases t <;> simp [projWalk, Level.isNeverZero, Level.eval]
      · rfl
    · rfl
  · rfl

theorem exists_proj_data_witness_refused (lps : List Nat) (Γ : LCtx) (c : TyCert) (e F : Expr) :
    checkTy ⟨E, lps⟩ Γ c ≠ some (.proj 30 0 e, F) := by
  intro h
  obtain ⟨us, params, F', hF⟩ := checkTy_proj_inv _ Γ c 30 0 e F h
  rw [exists_projType_none] at hF
  contradiction

/-! ## 3. Dependent `let` -/

def eqApp (a b : Expr) : Expr := Expr.mkApps (.const 10 [.succ .zero]) [natT, a, b]
def one : Expr := .lit (.natVal 1)
/-- `let x : Nat := 1; let h : x = 1 := Eq.refl x; h`. -/
def letVal : Expr :=
  .letE natT one (.letE (eqApp (.bvar 0) one) (Expr.mkApps (.const 11 [.succ .zero]) [natT, .bvar 0]) (.bvar 0))
def letTy : Expr := eqApp one one
def letCert : ValCert := (Prover.valueC E [] fuel letTy letVal).getD default

theorem letCert_ok : (checkDecl E (.thm 70 [] letTy letVal) (.val letCert)).isSome = true := by
  decide

theorem dependent_let_zeta_accepted :
    (∃ env', checkDecl E (.thm 70 [] letTy letVal) (.val letCert) = some env') ∧
      HasType ⟨E, []⟩ [] letVal letTy ∧
      checkConv ⟨E, []⟩ [.ldecl 0 natT one] (.zetaFVar 0) = some (.fvar 0, one) ∧
      checkConv ⟨E, []⟩ [.cdecl 0 natT] (.zetaFVar 0) = none := by
  obtain ⟨env', h⟩ := Option.isSome_iff_exists.1 letCert_ok
  have hs := checkDeclCert_sound _ _ _ _ h
  exact ⟨⟨env', h⟩, hs.2.1, by decide, by decide⟩

/-! ## 4. Strict positivity sees through definitions -/

def hide1 : Expr := .app (.lam typeS (.forallE (.bvar 0) (.const 20 []))) (.const 60 [])
def hide2 : Expr := .forallE (.const 60 []) (.const 20 [])

theorem whnf_hide2 : ∀ k, whnfN E k hide2 = hide2
  | 0 => rfl
  | _ + 1 => rfl

theorem whnf_hideBad : ∀ n, whnfN E n hideBad = hideBad ∨ whnfN E n hideBad = hide1 ∨
    whnfN E n hideBad = hide2
  | 0 => .inl rfl
  | 1 => .inr (.inl (by decide))
  | k + 2 => by
    have : whnfN E (k + 2) hideBad = whnfN E k hide2 := by
      show (match headStep E hideBad with
        | some e' => whnfN E (k + 1) e'
        | none => hideBad) = _
      rw [show headStep E hideBad = some hide1 by decide]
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

theorem level_assoc_absorb_accepted (T : TCtx) (Γ : LCtx) (u w : Level) :
    DefEq T Γ (.sort (.max u (.max (.succ u) w))) (.sort (.max (.succ u) w)) := by
  apply checkConvCert_sound T Γ (.sortEq (.max u (.max (.succ u) w)) (.max (.succ u) w))
  simp [checkConv, Level.assoc_absorb]

/-- The procedure itself decides an instance with distinct parameters. -/
theorem level_assoc_absorb_decided :
    Level.equiv (.max (.param 0) (.max (.succ (.param 0)) (.param 1)))
      (.max (.succ (.param 0)) (.param 1)) = true ∧
    Level.equiv (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) = false ∧
    Level.leq (.param 0) (.imax (.param 1) (.param 0)) = true := by decide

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
    checkValue_undeclared _ _ _ _ _ _ sorryAx (by simp [Expr.consts]) (by decide)
  have hf : checkValue E n lps ty (.fvar 0) c = none :=
    checkValue_dangling _ _ _ _ _ _ (.inr rfl)
  simp [checkDecl, hs, hf]

end PanZk.ZkLean.Teeth
