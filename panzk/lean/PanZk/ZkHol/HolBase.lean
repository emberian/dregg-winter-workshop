-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolTheoryToLean
import PanZk.ZkHol.HolBaseEnv
import PanZk.HolMeta.BaseModel

/-!
# HOL4's base theory in the Lean kernel

`baseDefs` reads the constants of HOL4's `bool` as Lean's connectives: `!` at a type is `fun P => ∀ x, P x`, `==>` is `fun p q => p → q`, and `@` is the
choice function of `HolBaseEnv.choiceEnv` at the type and an element of it. `base_holds`: under these meanings each of the twenty axioms at the root of HOL4's
export (`axioms`) has a proof term in every environment with the declarations of `baseEnv`. So
`hol4_to_lean`: a theorem derived from those axioms is a theorem of that kernel.
-/

namespace PanZk.ZkHol.HolBase

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.HolMeta.BaseTerms
open PanZk.ZkLean
open PanZk.ZkHol.HolToLean
open PanZk.ZkHol.HolBaseEnv

set_option autoImplicit false

def selName : OTName := ⟨["HOL4", "min", "@"]⟩

/-- The constants of HOL4's base and their meanings. -/
def baseDefs : List ConstDef :=
  [{ name := tName, gty := bo, e := .const iT [] },
    { name := fName, gty := bo, e := .const iF [] },
    { name := notName, gty := ar bo bo, e := .const iNot [] },
    { name := impName, gty := ar bo (ar bo bo), e := .const iImp [] },
    { name := andName, gty := ar bo (ar bo bo), e := .const iAnd [] },
    { name := orName, gty := ar bo (ar bo bo), e := .const iOr [] },
    { name := allName, gty := ar (ar (tv "A") bo) bo, vs := ["A"], e := .const iAll [] },
    { name := exName, gty := ar (ar (tv "A") bo) bo, vs := ["A"], e := .const iEx [] },
    { name := selName, gty := ar (ar (tv "A") bo) (tv "A"), vs := ["A"], ws := ["A"], e := .const iCh [] }]

theorem baseDefs_noEq : NoEq baseDefs := by
  intro d hd
  have : (baseDefs.all fun d => decide (d.name ≠ eqName)) = true := by decide
  exact .inl (by simpa using List.all_eq_true.mp this d hd)

/-- `T` declares what `baseEnv` does. -/
def Extends (T : TCtx) : Prop := ∀ c ci, baseEnv.find? c = some ci → T.env.find? c = some ci

variable {T : TCtx}

theorem baseKit_ok (hT : Extends T) : baseKit.Ok T :=
  constKit_ok (hT _ _ rfl) (hT _ _ rfl) (hT _ _ rfl) (hT _ _ rfl) (hT _ _ rfl) (hT _ _ rfl)

/-! ## The axioms, as HOL terms -/

/-- What `articles/hol4/prove_base_assums.ot.art` takes as axioms beside those of `BoolDefs`. -/
def assums : List Term :=
  let b2 := ar bo (ar bo bo)
  let two := fun n x y => ap (ap (cn n b2) x (ar bo bo)) y bo
  let eq := two ⟨["="]⟩
  let imp := two ⟨["HOL4", "min", "==>"]⟩
  let T := cn ⟨["HOL4", "bool", "T"]⟩ bo
  let F := cn ⟨["HOL4", "bool", "F"]⟩ bo
  let not := fun x => ap (cn ⟨["HOL4", "bool", "~"]⟩ (ar bo bo)) x bo
  let all := fun x => ap (cn ⟨["HOL4", "bool", "!"]⟩ (ar (ar bo bo) bo)) (lm bo x (ar bo bo)) bo
  let v := fun i => bv i bo
  [all (all (all (eq (imp (v 2) (imp (v 1) (v 0))) (imp (two ⟨["HOL4", "bool", "/\\"]⟩ (v 2) (v 1)) (v 0))))),
    all (eq (eq (v 0) T) (v 0)), all (eq (eq (v 0) F) (not (v 0))), all (eq (imp F (v 0)) T),
    all (eq (imp (v 0) F) (not (v 0))), all (eq (imp T (v 0)) (v 0)), all (eq (imp (v 0) T) T)]

/-- HOL4's base: what the two articles at the root of its export take as axioms. -/
def axioms : List Term := BoolDefs.axioms ++ assums

/-! ## The translation of each constant -/

theorem tr_bo (V : Val) : trTy V bo = propE := trTy_bool V 0
theorem tr_ar (V : Val) (α β : HolType) : trTy V (ar α β) = .forallE (trTy V α) (trTy V β) := trTy_arrow V 0 α β
theorem tr_tv (V : Val) (s : String) : trTy V (tv s) = V.tv s := rfl

theorem tc_eq (V : Val) (α : HolType) :
    trConst baseKit V ⟨["="]⟩ .undef (ar α (ar α bo)) = .app (.const 1 []) (trTy V α) := by
  simp [trConst, eqHead?, eqDom?, ar, arrowAt, bo, boolAt, eqName, baseKit, constKit]

section
variable {V : Val} {wit : HolType → Expr} (a : Agrees baseDefs V wit)
include a

/-- The definition `i` of the list, at the instance `σ`. -/
theorem tc_def (i : Nat) (h : i < baseDefs.length) (σ : String → HolType) :
    trConst baseKit V baseDefs[i].name baseDefs[i].prov (tySubst σ baseDefs[i].gty) = baseDefs[i].at V wit σ :=
  (trConst_def baseDefs_noEq (List.getElem_mem h) V _).trans (a _ (List.getElem_mem h) σ)

theorem tc_T : trConst baseKit V ⟨["HOL4", "bool", "T"]⟩ .undef bo = .const iT [] := tc_def a 0 (by decide) fun _ => bo
theorem tc_F : trConst baseKit V ⟨["HOL4", "bool", "F"]⟩ .undef bo = .const iF [] := tc_def a 1 (by decide) fun _ => bo
theorem tc_not : trConst baseKit V ⟨["HOL4", "bool", "~"]⟩ .undef (ar bo bo) = .const iNot [] := tc_def a 2 (by decide) fun _ => bo
theorem tc_imp : trConst baseKit V ⟨["HOL4", "min", "==>"]⟩ .undef (ar bo (ar bo bo)) = .const iImp [] := tc_def a 3 (by decide) fun _ => bo
theorem tc_and : trConst baseKit V ⟨["HOL4", "bool", "/\\"]⟩ .undef (ar bo (ar bo bo)) = .const iAnd [] := tc_def a 4 (by decide) fun _ => bo
theorem tc_or : trConst baseKit V ⟨["HOL4", "bool", "\\/"]⟩ .undef (ar bo (ar bo bo)) = .const iOr [] := tc_def a 5 (by decide) fun _ => bo
theorem tc_all (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "!"]⟩ .undef (ar (ar α bo) bo) = .app (.const iAll []) (trTy V α) :=
  tc_def a 6 (by decide) fun _ => α
theorem tc_ex (α : HolType) : trConst baseKit V ⟨["HOL4", "bool", "?"]⟩ .undef (ar (ar α bo) bo) = .app (.const iEx []) (trTy V α) :=
  tc_def a 7 (by decide) fun _ => α
theorem tc_sel (α : HolType) :
    trConst baseKit V ⟨["HOL4", "min", "@"]⟩ .undef (ar (ar α bo) α) = .app (.app (.const iCh []) (trTy V α)) (wit α) :=
  tc_def a 8 (by decide) fun _ => α

end

/-! ## The axioms -/

/-- The type of the axiom `i`: `Π (A B : Type) (_ : A), stmt`. -/
def axTy (i : Nat) : Expr := (infoOf (baseDecls.getD (12 + i) default)).type

/-- The axiom's constant at two types and an element of the first. -/
def axTm (i : Nat) (A B a : Expr) : Expr := .app (.app (.app (.const (iAx i) []) A) B) a

private theorem cast {Γ : LCtx} {e A B : Expr} (h : HasType T Γ e A) (eq : A = B) : HasType T Γ e B := eq ▸ h

/-- Both sides of an axiom's statement computed: the declared type at `A`, `B` and `a`, and the translation of the HOL term. -/
local macro "base_statement" "[" ax:ident "]" ag:ident h:ident* : tactic => do
  let hs ← h.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:ident)
  `(tactic| simp [$ax:ident, ap, lm, bv, cn, trTm, tr_ar, tr_bo, tr_tv, tc_eq, tc_T $ag, tc_F $ag, tc_not $ag, tc_imp $ag, tc_and $ag,
    tc_or $ag, tc_all $ag, tc_ex $ag, tc_sel $ag, Expr.instAt, Expr.liftLoose, propE, $hs,*])

/-- What the axiom `i` says at `A`, `B` and `a` is the translation of `axioms[i]`. -/
theorem ax_typed (hT : Extends T) {V : Val} {b : Nat} {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ)
    (w : Witness T V b Γ wit) (ag : Agrees baseDefs V wit) :
    ∀ c ∈ axioms, ∃ p, HasType T Γ p (trTm baseKit V [] 0 c) := by
  have hA := hV.tvC "A"
  have hB := hV.tvC "B"
  have hw := w.clean (tv "A")
  have lA := fun d => hA.lift 0 d
  have lB := fun d => hB.lift 0 d
  have lw := fun d => hw.lift 0 d
  have iA := fun c v => hA.inst c v
  have iB := fun c v => hB.inst c v
  have tA := hV.tvT "A" Γ (Ext.rfl' Γ)
  have tB := hV.tvT "B" Γ (Ext.rfl' Γ)
  have tw := w.typed (tv "A") Γ (Ext.rfl' Γ)
  -- the constant applied, at the type its three applications compute
  have go : ∀ (i : Nat) (s : Expr), baseEnv.find? (iAx i) = some (infoOf (baseDecls.getD (12 + i) default)) →
      axTy i = .forallE typeE (.forallE typeE (.forallE (.bvar 1) s)) →
      (infoOf (baseDecls.getD (12 + i) default)).lparams = [] →
      (axTy i).instLevels [] [] = axTy i →
      HasType T Γ (axTm i (V.tv "A") (V.tv "B") (wit (tv "A")))
        (Expr.instAt 0 (wit (tv "A")) (Expr.instAt 1 (V.tv "B") (Expr.instAt 2 (V.tv "A") s))) := by
    intro i s hf hs hp hl
    have h0 := const_hasType (hT _ _ hf) hp hl Γ
    rw [show (infoOf (baseDecls.getD (12 + i) default)).type = axTy i from rfl, hs] at h0
    have h1 := (h0.app tA).app tB
    have e : Expr.instAt 0 (V.tv "B") (Expr.liftLoose 0 0 (V.tv "A")) = V.tv "A" := by rw [lA, iA]
    simp only [Expr.inst1, Expr.instAt] at h1
    simp [lA, iA] at h1
    exact h1.app tw
  intro c hc
  simp only [axioms, assums, BoolDefs.axioms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, cast (go 0 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax0] ag lA lB lw iA iB
  · refine ⟨_, cast (go 1 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax1] ag lA lB lw iA iB
  · refine ⟨_, cast (go 2 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax2] ag lA lB lw iA iB
  · refine ⟨_, cast (go 3 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax3] ag lA lB lw iA iB
  · refine ⟨_, cast (go 4 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax4] ag lA lB lw iA iB
  · refine ⟨_, cast (go 5 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax5] ag lA lB lw iA iB
  · refine ⟨_, cast (go 6 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax6] ag lA lB lw iA iB
  · refine ⟨_, cast (go 7 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax7] ag lA lB lw iA iB
  · refine ⟨_, cast (go 8 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax8] ag lA lB lw iA iB
  · refine ⟨_, cast (go 9 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax9] ag lA lB lw iA iB
  · refine ⟨_, cast (go 10 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax10] ag lA lB lw iA iB
  · refine ⟨_, cast (go 11 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax11] ag lA lB lw iA iB
  · refine ⟨_, cast (go 12 _ rfl rfl rfl rfl) ?_⟩
    base_statement [BoolDefs.ax12] ag lA lB lw iA iB
  · refine ⟨_, cast (go 13 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 14 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 15 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 16 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 17 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 18 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB
  · refine ⟨_, cast (go 19 _ rfl rfl rfl rfl) ?_⟩
    base_statement [bv] ag lA lB lw iA iB

/-- **HOL4's base axioms hold in the Lean kernel**, over equality and choice. -/
theorem base_holds (hT : Extends T) {c : Term} (hc : c ∈ axioms) : AxHolds baseKit T baseDefs [] c :=
  fun _ b _ _ hV w ag _ _ hΓ =>
    ax_typed hT (hV.mono (Nat.le_refl b) hΓ) ⟨w.clean, fun t Γ₂ h₂ => w.typed t Γ₂ (hΓ.trans h₂)⟩ ag c hc

/-- The axioms of a theory are among HOL4's twenty. -/
def OverBase (axs : List (List Term × Term)) : Prop := ∀ hs c, (hs, c) ∈ axs → hs = [] ∧ c ∈ axioms

theorem overBase_holds (hT : Extends T) {axs : List (List Term × Term)} (h : OverBase axs) :
    ∀ hs c, (hs, c) ∈ axs → AxHolds baseKit T baseDefs hs c := fun hs c m => by
  obtain ⟨rfl, hc⟩ := h hs c m
  exact base_holds hT hc

/-- **A theorem that HOL4 derives from its base is a theorem of the Lean kernel.** -/
theorem hol4_to_lean (hT : Extends T) {axs : List (List Term × Term)} (hax : OverBase axs) {hs : List Term} {c : Term}
    (d : Deriv axs hs c) {V : Val} {b : Nat} {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ) (w : Witness T V b Γ wit)
    (ag : Agrees baseDefs V wit) : ∃ p, HasType T Γ p (trSeq baseKit V hs c) :=
  theory_to_lean (baseKit_ok hT) baseDefs_noEq (overBase_holds hT hax) d hV w ag

/-! ## Valuations that agree with the base -/

/-- `α` in `(α → β) → γ`. -/
def domOf? : HolType → Option HolType
  | .mk _ (.op _ _ [.mk _ (.op _ _ [α, _]), _]) => some α
  | _ => none

/-- The base constant `n : ty`, when it is one. -/
def baseCn (A : Carriers) (n : OTName) (p : CProv) (ty : HolType) : Option Expr :=
  let α := (domOf? ty).getD bo
  match p with
  | .undef =>
  if n = tName ∧ ty = bo then some (.const iT [])
  else if n = fName ∧ ty = bo then some (.const iF [])
  else if n = notName ∧ ty = ar bo bo then some (.const iNot [])
  else if n = impName ∧ ty = ar bo (ar bo bo) then some (.const iImp [])
  else if n = andName ∧ ty = ar bo (ar bo bo) then some (.const iAnd [])
  else if n = orName ∧ ty = ar bo (ar bo bo) then some (.const iOr [])
  else if n = allName ∧ ty = ar (ar α bo) bo then some (.app (.const iAll []) (trTy A.tys α))
  else if n = exName ∧ ty = ar (ar α bo) bo then some (.app (.const iEx []) (trTy A.tys α))
  else if n = selName ∧ ty = ar (ar α bo) α then some (.app (.app (.const iCh []) (trTy A.tys α)) (A.wit α))
  else none
  | _ => none

/-- Carriers with the base constants read as `baseDefs` says and every other name as before. -/
def withBase (A : Carriers) : Carriers := { A with cn := fun n p ty => (baseCn A n p ty).or (A.cn n p ty) }

theorem withBase_tys (A : Carriers) : (withBase A).tys = A.tys := rfl

mutual
theorem withBase_wit (A : Carriers) : (t : HolType) → (withBase A).wit t = A.wit t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by
    unfold Carriers.wit
    split
    · rfl
    · rename_i a b
      simp only [withBase_wit A b, withBase_tys]; rfl
    · rfl
end

theorem withBase_agrees (A : Carriers) : Agrees baseDefs (withBase A).val A.wit := by
  intro d hd σ
  simp only [baseDefs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine Eq.trans ?_ (ConstDef.at_congr _ (V := A.tys) (V' := (withBase A).val) rfl rfl A.wit σ)
    simp [withBase, Carriers.val, baseCn, domOf?, ConstDef.at, tySubst, tySubstList, ar, arrowAt, bo, boolAt,
      tName, fName, notName, impName, andName, orName, allName, exName, selName]
    all_goals first | rfl | exact ⟨rfl, rfl⟩

theorem withBase_ok (hT : Extends T) {A : Carriers} {b : Nat} {Γ : LCtx} (hA : A.Ok T b Γ) : (withBase A).Ok T b Γ := by
  have tyC : ∀ t, Clean b (trTy A.tys t) := clean_trTy hA.tvC hA.opC
  have tyT : ∀ t Γ', Ext Γ Γ' → HasType T Γ' (trTy A.tys t) typeE := fun t Γ' h => trTy_hasType' t ((Carriers.tysOk hA).mono h)
  have con : ∀ i k, baseEnv.find? i = some (infoOf (baseDecls.getD k default)) →
      (infoOf (baseDecls.getD k default)).lparams = [] →
      (infoOf (baseDecls.getD k default)).type.instLevels [] [] = (infoOf (baseDecls.getD k default)).type →
      ∀ Γ', HasType T Γ' (.const i []) (infoOf (baseDecls.getD k default)).type := fun i k h hp hl Γ' => const_hasType (hT _ _ h) hp hl Γ'
  have cC : ∀ i, Clean b (.const i []) := fun i => ⟨rfl, fun _ _ => rfl⟩
  have base : ∀ n p ty e, baseCn A n p ty = some e → Clean b e ∧ ∀ Γ', Ext Γ Γ' → HasType T Γ' e (trTy A.tys ty) := by
    intro n p ty e h
    unfold baseCn at h
    split at h
    · generalize (domOf? ty).getD bo = α at h
      dsimp only at h
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_bo]; exact con iT 0 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_bo]; exact con iF 1 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_ar, tr_bo]; exact con iNot 2 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_ar, tr_ar, tr_bo]; exact con iImp 3 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_ar, tr_ar, tr_bo]; exact con iAnd 4 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨cC _, fun Γ' _ => by rw [tr_ar, tr_ar, tr_bo]; exact con iOr 5 rfl rfl rfl Γ'⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨clean_app (cC _) (tyC α), fun Γ' hΓ => by
          rw [tr_ar, tr_ar, tr_bo]
          have h := (con iAll 6 rfl rfl rfl Γ').app (tyT α Γ' hΓ)
          simpa [Expr.inst1, Expr.instAt, (tyC α).lift 0 0] using h⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        exact ⟨clean_app (cC _) (tyC α), fun Γ' hΓ => by
          rw [tr_ar, tr_ar, tr_bo]
          have h := (con iEx 7 rfl rfl rfl Γ').app (tyT α Γ' hΓ)
          simpa [Expr.inst1, Expr.instAt, (tyC α).lift 0 0] using h⟩
      split at h
      · rename_i c; obtain ⟨-, rfl⟩ := c; cases h
        refine ⟨clean_app (clean_app (cC _) (tyC α)) (Carriers.clean_wit hA α), fun Γ' hΓ => ?_⟩
        rw [tr_ar, tr_ar, tr_bo]
        have h0 : HasType T Γ' (.const iCh []) chTy := const_hasType (hT iCh _ rfl) rfl rfl Γ'
        have l := fun d => (tyC α).lift 0 d
        have i := fun c v => (tyC α).inst c v
        have h1 := h0.app (tyT α Γ' hΓ)
        simp only [Expr.inst1, Expr.instAt] at h1
        simp only [l, ↓reduceIte, Nat.lt_irrefl] at h1
        have h2 := h1.app (Carriers.wit_hasType hA α Γ' hΓ)
        simpa [Expr.inst1, Expr.instAt, l, i] using h2
      · cases h
    · cases h
  refine ⟨hA.tvC, hA.twC, hA.opC, hA.owC, ?_, hA.fvC, hA.tvT, hA.twT, hA.opT, hA.owT, ?_, hA.fvT⟩
  all_goals
    intro n p ty e h
    simp only [withBase] at h
    cases hb : baseCn A n p ty with
    | some e' =>
      rw [hb] at h
      cases h
      first | exact (base n p ty _ hb).1 | exact (base n p ty _ hb).2
    | none =>
      rw [hb] at h
      first | exact hA.cnC n p ty e h | exact hA.cnT n p ty e h

/-- A reading of types and names extends to one with the base's constants, which is in the class of the base. -/
theorem withBase_mem (hT : Extends T) {A : Carriers} {b : Nat} {Γ : LCtx} (hA : A.Ok T b Γ) :
    (theoryClass (baseKit_ok hT) baseDefs baseDefs_noEq).mem (withBase A).val b Γ :=
  ⟨Carriers.val_ok (withBase_ok hT hA), A.wit, ⟨Carriers.clean_wit hA, fun t Γ' h => by
    rw [trTy_congr (V := (withBase A).val) (V' := A.tys) rfl rfl]; exact Carriers.wit_hasType hA t Γ' h⟩, withBase_agrees A⟩

end PanZk.ZkHol.HolBase

#assert_std_axioms PanZk.ZkHol.HolBase.base_holds PanZk.ZkHol.HolBase.hol4_to_lean PanZk.ZkHol.HolBase.withBase_mem
