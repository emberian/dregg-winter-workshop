-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelSound
import PanZk.ZkLean.Teeth

/-!
# PanZk.ZkLean.KernelFixture — the environment `Teeth.E` in any set model

`Teeth.E` is what `checkDecl` admits for `False`, `Eq`, `Nat` with literals, `Exists`, `TwoProp` and the definition
`Hide`. `fixtureModel M : EnvModel M E` gives its seventeen constants values in any `SetModel` and checks each
recursor's rules there:

* `Nat.rec` is recursion on numbers, and `Eq.rec` returns its minor premise, which is right because an inhabited equation
  has equal sides;
* `Exists.rec` and `TwoProp.rec` eliminate into `Prop` only, so what they compute is a proof and there is nothing to
  check. A `TwoProp.rec` into types would have to give two values at one proof.
-/

namespace PanZk.ZkLean.KernelModel

open PanZk.ZkLean PanZk.ZkLean.Teeth

set_option autoImplicit false

universe w
variable {N : Nat}

/-! ## The entries of `E` -/

local notation "Pi" => Expr.forallE
local notation "L" => Expr.lam
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app
abbrev eq3 (a b c : Expr) : Expr := Expr.const 10 [.param 0] ⬝ a ⬝ b ⬝ c

def natMot : Expr := Pi natT (.sort (.param 1))
def natStep : Expr := Pi natT (Pi (v 2 ⬝ v 0) (v 3 ⬝ (.const 3 [] ⬝ v 1)))
def eqMot : Expr := Pi (v 1) (Pi (eq3 (v 2) (v 1) (v 0)) (.sort (.param 1)))
def eqMin : Expr := v 0 ⬝ v 1 ⬝ (.const 11 [.param 0] ⬝ v 2 ⬝ v 1)
def exMot : Expr := Pi (.const 30 [.param 0] ⬝ v 1 ⬝ v 0) propS
def exMin : Expr := Pi (v 2) (Pi (v 2 ⬝ v 0) (v 2 ⬝ (.const 31 [.param 0] ⬝ v 4 ⬝ v 3 ⬝ v 1 ⬝ v 0)))
def twoT : Expr := .const 40 []

def natZeroRhs : Expr := L natMot (L (v 0 ⬝ .const 2 []) (L natStep (v 1)))
def natSuccRhs : Expr := L natMot (L (v 0 ⬝ .const 2 []) (L natStep (L natT
  (v 1 ⬝ v 0 ⬝ (.const 4 [.param 1] ⬝ v 3 ⬝ v 2 ⬝ v 1 ⬝ v 0)))))
def eqRhs : Expr := L (.sort (.param 0)) (L (v 0) (L eqMot (L eqMin (v 0))))

def natRecInfo : RecInfo := ⟨1, 0, 1, 2, 0, [⟨2, 0, natZeroRhs⟩, ⟨3, 1, natSuccRhs⟩], true⟩
def eqRecInfo : RecInfo := ⟨10, 2, 1, 1, 1, [⟨11, 0, eqRhs⟩], true⟩
def exRhs : Expr := L (.sort (.param 0)) (L (Pi (v 0) propS) (L exMot (L exMin (L (v 3) (L (v 3 ⬝ v 0)
  (v 2 ⬝ v 1 ⬝ v 0))))))
def exRecInfo : RecInfo := ⟨30, 2, 1, 1, 0, [⟨31, 2, exRhs⟩], false⟩
def twoRhs (i : Nat) : Expr := L (Pi twoT propS) (L (v 0 ⬝ .const 41 []) (L (v 1 ⬝ .const 42 []) (v i)))
def twoRecInfo : RecInfo := ⟨40, 0, 1, 2, 0, [⟨41, 0, twoRhs 1⟩, ⟨42, 0, twoRhs 0⟩], false⟩
def falseRecInfo : RecInfo := ⟨20, 0, 1, 0, 0, [], true⟩

/-- The declarations of `E`, written out. -/
def entries : List ConstInfo :=
  [⟨50, [], hideTy, .defn hideVal⟩,
   ⟨40, [], propS, .induct ⟨0, 0, [41, 42], [40], false, .zero, []⟩⟩,
   ⟨41, [], twoT, .ctor 40 0 0 0⟩,
   ⟨42, [], twoT, .ctor 40 1 0 0⟩,
   ⟨43, [], Pi (Pi twoT propS) (Pi (v 0 ⬝ .const 41 []) (Pi (v 1 ⬝ .const 42 []) (Pi twoT (v 3 ⬝ v 0)))),
     .recursor twoRecInfo⟩,
   ⟨30, [0], Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) propS), .induct ⟨2, 0, [31], [30], false, .zero, [false, true]⟩⟩,
   ⟨31, [0], Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi (v 1) (Pi (v 1 ⬝ v 0) (.const 30 [.param 0] ⬝ v 3 ⬝ v 2)))),
     .ctor 30 0 2 2⟩,
   ⟨32, [0], Pi (.sort (.param 0)) (Pi (Pi (v 0) propS) (Pi exMot (Pi exMin
     (Pi (.const 30 [.param 0] ⬝ v 3 ⬝ v 2) (v 2 ⬝ v 0))))), .recursor exRecInfo⟩,
   ⟨1, [], typeS, .induct ⟨0, 0, [2, 3], [1], true, .succ .zero, []⟩⟩,
   ⟨2, [], natT, .ctor 1 0 0 0⟩,
   ⟨3, [], Pi natT natT, .ctor 1 1 0 1⟩,
   ⟨4, [1], Pi natMot (Pi (v 0 ⬝ .const 2 []) (Pi natStep (Pi natT (v 3 ⬝ v 0)))), .recursor natRecInfo⟩,
   ⟨10, [0], Pi (.sort (.param 0)) (Pi (v 0) (Pi (v 1) propS)), .induct ⟨2, 1, [11], [10], false, .zero, []⟩⟩,
   ⟨11, [0], Pi (.sort (.param 0)) (Pi (v 0) (eq3 (v 1) (v 0) (v 0))), .ctor 10 0 2 0⟩,
   ⟨12, [1, 0], Pi (.sort (.param 0)) (Pi (v 0) (Pi eqMot (Pi eqMin (Pi (v 3) (Pi (eq3 (v 4) (v 3) (v 0))
     (v 3 ⬝ v 1 ⬝ v 0)))))), .recursor eqRecInfo⟩,
   ⟨20, [], propS, .induct ⟨0, 0, [], [20], false, .zero, []⟩⟩,
   ⟨21, [1], Pi (Pi (.const 20 []) (.sort (.param 1))) (Pi (.const 20 []) (v 1 ⬝ v 0)), .recursor falseRecInfo⟩]

theorem E_entries : E.consts = entries ∧ E.natIds = some (1, 2, 3) := by decide +kernel

theorem find_entries {c : Nat} {ci : ConstInfo} (h : E.find? c = some ci) : ci ∈ entries ∧ ci.name = c := by
  unfold Env.find? at h
  rw [E_entries.1] at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## Building denotations -/

section Build
variable {M : SetModel.{w} N} {C : Vals M} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem ty_pi {A B : Expr} {Av : M.V} {Bv : M.V → M.V} (hA : Ty M C ℓ ρ A σ Av)
    (hB : ∀ x, M.El x Av → Ty M C ℓ ρ B ((x, Av) :: σ) (Bv x)) : Ty M C ℓ ρ (.forallE A B) σ (M.pi Av Bv) :=
  ⟨Av, Bv, hA, hB, rfl⟩

theorem den_app {f a : Expr} {A : M.V} (B : M.V → M.V) {fv av : M.V} (hf : Den M C ℓ ρ f σ fv (M.pi A B))
    (ef : M.El fv (M.pi A B)) (ha : Den M C ℓ ρ a σ av A) (ea : M.El av A) :
    Den M C ℓ ρ (.app f a) σ (M.app fv av) (B av) := .of ⟨A, B, fv, av, hf, ef, ha, ea, rfl, rfl⟩

theorem den_var {i : Nat} {x T : M.V} (h : σ[i]? = some (x, T)) (e : M.El x T) : Den M C ℓ ρ (.bvar i) σ x T := .of ⟨h, e⟩

theorem den_const {c : Nat} {us : List Level} {x T : M.V} (h : C c (us.map (Level.eval ℓ)) = (x, T)) (e : M.El x T) :
    Den M C ℓ ρ (.const c us) σ x T := .of ⟨h, e⟩

theorem den_sort (u : Level) : Den M C ℓ ρ (.sort u) σ (M.U (u.eval ℓ)) (M.U (u.eval ℓ + 1)) := .of ⟨rfl, rfl⟩

theorem den_lam {A b : Expr} {Av : M.V} {F B : M.V → M.V} (hA : Ty M C ℓ ρ A σ Av)
    (hb : ∀ x, M.El x Av → Den M C ℓ ρ b ((x, Av) :: σ) (F x) (B x) ∧ M.El (F x) (B x)) :
    Den M C ℓ ρ (.lam A b) σ (M.lam Av F) (M.pi Av B) ∧ M.El (M.lam Av F) (M.pi Av B) :=
  ⟨.of ⟨Av, F, B, hA, hb, rfl, rfl⟩, M.lam_mem _ _ _ fun x hx => (hb x hx).2⟩

/-- A redex over a family of denotations of the body. -/
theorem den_redex {f a : Expr} {A av : M.V} {F B : M.V → M.V} (hf : Den M C ℓ ρ f σ (M.lam A F) (M.pi A B) ∧
    M.El (M.lam A F) (M.pi A B)) (ha : Den M C ℓ ρ a σ av A) (ea : M.El av A) :
    Den M C ℓ ρ (.app f a) σ (F av) (B av) ∧ M.El (F av) (B av) := by
  have h := den_app B hf.1 hf.2 ha ea
  have e := M.app_mem _ _ _ _ hf.2 ea
  rw [M.beta _ _ _ ea] at h e
  exact ⟨h, e⟩

/-! ## Reading spines back -/

/-- `f` denotes only at the true proposition, or as `F x : T x` for some `x` with `R x`. -/
def Reads (C : Vals M) (ℓ : Nat → Nat) (ρ : Nat → Pt M) (σ : List (Pt M)) (f : Expr) {X : Type w}
    (R : X → Prop) (F T : X → M.V) : Prop :=
  ∀ y S, Den M C ℓ ρ f σ y S → S = M.tr ∨ ∃ x, R x ∧ y = F x ∧ S = T x

theorem Reads.const {c : Nat} {us : List Level} {x T : M.V} (h : C c (us.map (Level.eval ℓ)) = (x, T)) :
    Reads C ℓ ρ σ (.const c us) (fun _ : PUnit => True) (fun _ => x) fun _ => T := by
  rintro y S (e | ⟨e, _⟩)
  · exact Or.inl e
  · rw [h] at e
    simp only [Prod.mk.injEq] at e
    exact Or.inr ⟨⟨⟩, trivial, e.1.symm, e.2.symm⟩

/-- An argument of a spine lies in the domain that the head declares. -/
theorem Reads.app {f a : Expr} {X : Type w} {R : X → Prop} {F A : X → M.V} {B : X → M.V → M.V}
    (h : Reads C ℓ ρ σ f R F fun x => M.pi (A x) (B x)) :
    Reads C ℓ ρ σ (.app f a) (fun p : X × M.V => R p.1 ∧ Den M C ℓ ρ a σ p.2 (A p.1) ∧ M.El p.2 (A p.1))
      (fun p => M.app (F p.1) p.2) fun p => B p.1 p.2 := by
  rintro y S (e | ⟨A', B', fv, av, hf, ef, ha, ea, rfl, rfl⟩)
  · exact Or.inl e
  by_cases ht : M.pi A' B' = M.tr
  · exact Or.inl ((M.pi_tr _ _).1 ht _ ea)
  rcases h _ _ hf with e | ⟨x, hx, rfl, e⟩
  · exact absurd e ht
  · obtain ⟨rfl, hB⟩ := M.pi_inj _ _ _ _ _ ef ht e
    exact Or.inr ⟨(x, av), ⟨hx, ha, ea⟩, rfl, hB _ ea⟩

/-- A head at the true proposition keeps its spine there. -/
theorem spine_tr {f : Expr} (h : ∀ y S, Den M C ℓ ρ f σ y S → S = M.tr) : ∀ (as : List Expr) (y S : M.V),
    Den M C ℓ ρ (Expr.mkApps f as) σ y S → S = M.tr
  | [], y, S, d => h y S d
  | a :: as, y, S, d => spine_tr (f := .app f a) (fun y S d => by
      rcases d with e | ⟨A, B, fv, av, hf, _, _, ea, _, rfl⟩
      · exact e
      · exact (M.pi_tr _ _).1 (h _ _ hf) _ ea) as y S d

end Build

/-! ## Values -/

section Values
variable (M : SetModel.{w} N)

open Classical in
noncomputable def eqv (a b : M.V) : M.V := if a = b then M.tr else M.fa

open Classical in
noncomputable def exv (α p : M.V) : M.V := if ∃ x, M.El x α ∧ M.app p x = M.tr then M.tr else M.fa

open Classical in
noncomputable def succv : M.V := M.lam M.nat fun x => if h : ∃ n, x = M.num n then M.num (choose h + 1) else M.pt

open Classical in
noncomputable def recv (z s x : M.V) : M.V :=
  if h : ∃ n, x = M.num n then Nat.rec z (fun k ih => M.app (M.app s (M.num k)) ih) (choose h) else M.pt

abbrev motT (u : Nat) : M.V := M.pi M.nat fun _ => M.U u
noncomputable abbrev stepT (m : M.V) : M.V := M.pi M.nat fun n => M.pi (M.app m n) fun _ => M.app m (M.app (succv M) n)
noncomputable abbrev eqMotT (u α a : M.V) : M.V := M.pi α fun b => M.pi (eqv M a b) fun _ => u

/-- Value and type of each constant of `E`. The constants whose type is a true proposition are proofs. -/
noncomputable def constVal (c : Nat) (ns : List Nat) : Pt M :=
  match c with
  | 1 => (M.nat, M.U 1)
  | 2 => (M.num 0, M.nat)
  | 3 => (succv M, M.pi M.nat fun _ => M.nat)
  | 4 => (M.lam (motT M (ns.getD 0 0)) fun m => M.lam (M.app m (M.num 0)) fun z => M.lam (stepT M m) fun s =>
        M.lam M.nat fun n => recv M z s n,
      M.pi (motT M (ns.getD 0 0)) fun m => M.pi (M.app m (M.num 0)) fun _ => M.pi (stepT M m) fun _ =>
        M.pi M.nat fun n => M.app m n)
  | 10 => (M.lam (M.U (ns.getD 0 0)) fun α => M.lam α fun a => M.lam α fun b => eqv M a b,
      M.pi (M.U (ns.getD 0 0)) fun α => M.pi α fun _ => M.pi α fun _ => M.U 0)
  | 12 => (M.lam (M.U (ns.getD 1 0)) fun α => M.lam α fun a => M.lam (eqMotT M (M.U (ns.getD 0 0)) α a) fun m =>
        M.lam (M.app (M.app m a) M.pt) fun h => M.lam α fun b => M.lam (eqv M a b) fun _ => h,
      M.pi (M.U (ns.getD 1 0)) fun α => M.pi α fun a => M.pi (eqMotT M (M.U (ns.getD 0 0)) α a) fun m =>
        M.pi (M.app (M.app m a) M.pt) fun _ => M.pi α fun b => M.pi (eqv M a b) fun e => M.app (M.app m b) e)
  | 20 => (M.fa, M.U 0)
  | 30 => (M.lam (M.U (ns.getD 0 0)) fun α => M.lam (M.pi α fun _ => M.U 0) fun p => exv M α p,
      M.pi (M.U (ns.getD 0 0)) fun α => M.pi (M.pi α fun _ => M.U 0) fun _ => M.U 0)
  | 40 => (M.tr, M.U 0)
  | 50 => (M.lam (M.U 1) fun X => M.pi X fun _ => M.fa, M.pi (M.U 1) fun _ => M.U 0)
  | _ => (M.pt, M.tr)

/-- No structure of `E` has projections. -/
noncomputable def val : Vals M := { const := constVal M }

variable {M}

theorem eqv_U (a b : M.V) : M.El (eqv M a b) (M.U 0) := by
  unfold eqv; split
  · exact M.tr_U
  · exact M.fa_U

end Values

end PanZk.ZkLean.KernelModel
