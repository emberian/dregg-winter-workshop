-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelFamilies
import PanZk.ZkLean.KernelPreludeConsistency
import PanZk.ZkLean.KernelSets
import PanZk.ZkLean.HolographicEnv

/-!
# PanZk.ZkLean.KernelGrammar — a set model of every environment that a grammar of declarations builds

`Built N cs` says that the declarations `cs`, newest first, come from the empty environment by steps of three kinds:

* a plain inductive type `S : Data`: the type, its constructors and its recursor, as `decls` writes them. It has at least one
  constructor without fields or without recursive ones, each field is of the type itself or of a plain type declared before, and it is not a
  structure (two constructors, or a recursive field);
* a nonrecursive family with any number of constructors, each carrying a product of earlier
  modeled types. This includes enumerations and structures with projections;
* a definition or a theorem without universe parameters, whose value has a derivation at its type over the declarations before it, in which
  the levels of the sorts that are typed are below `N`.

`built_model` gives a set model with `N` universes of every such environment, with small subsets of numbers (`CodeSets`). The concrete three-universe model supplies them.
So no derivation below `N` over it proves `∀ P : Prop, P` (`built_consistent`), and an accepted run of the certificate checker at that goal exhibits a
hash event (`receiver_refutes`), three universes being there without hypothesis (`KernelSets.threeUniverses`).

**Outside the grammar**: types with parameters or indices, mutual and nested ones, inductive propositions (`Eq`, `And`, `Exists`), `Nat` literals, and declarations with universe parameters other than recursors. `KernelPreludeModel` and
`VaultFloorModel` give models of environments with some of these, one environment at a time. `checkPlain` runs `checkDecl` and checks
the resulting declarations against the grammar. `checkPlain_sound` gives the model and
constructor and recursor rules for every accepted extension.
-/

namespace PanZk.ZkLean.KernelGrammar

open PanZk.ZkLean PanZk.ZkLean.KernelData
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.KernelConsistency (Below)
open Rep

set_option autoImplicit false
set_option maxHeartbeats 1200000

universe w
variable {N : Nat} {M : SetModel.{w} N}

/-! ## Terms over given names -/

/-- Every constant of `e` is in `cs`, no level of `e` has a parameter, and `e` has no free variable and no projection. -/
def over (cs : List Nat) : Expr → Bool
  | .bvar _ | .lit _ => true
  | .fvar _ | .proj _ _ _ => false
  | .sort u => u.paramsIn []
  | .const c us => cs.contains c && us.all (Level.paramsIn [])
  | .app f a | .lam f a | .forallE f a => over cs f && over cs a
  | .letE A a b => over cs A && over cs a && over cs b

theorem eval_closed {ℓ ℓ' : Nat → Nat} : ∀ {u : Level}, u.paramsIn [] = true → u.eval ℓ = u.eval ℓ' := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih => intro h; exact congrArg (· + 1) (ih h)
  | max a b iha ihb | imax a b iha ihb =>
    intro h
    simp only [Level.paramsIn, Level.params, List.all_append, Bool.and_eq_true] at h
    simp only [Level.eval, iha h.1, ihb h.2]
  | param p => intro h; simp [Level.paramsIn, Level.params] at h

theorem map_eval_closed {ℓ ℓ' : Nat → Nat} {us : List Level} (h : us.all (Level.paramsIn []) = true) :
    us.map (Level.eval ℓ) = us.map (Level.eval ℓ') :=
  List.map_congr_left fun u hu => eval_closed (List.all_eq_true.1 h u hu)

/-- What a term over `cs` denotes depends on the values of `cs` alone. -/
theorem sem_over {C C' : Vals M} {ℓ ℓ' : Nat → Nat} {ρ ρ' : Nat → Pt M} {cs : List Nat} (hC : ∀ c ∈ cs, ∀ ns, C c ns = C' c ns) :
    ∀ {e : Expr}, over cs e = true → sem M C ℓ ρ e = sem M C' ℓ' ρ' e := by
  intro e
  induction e with
  | bvar i => intro _; rfl
  | lit l => intro _; cases l; rfl
  | fvar _ | proj _ _ _ _ => intro h; simp [over] at h
  | sort u => intro h; simp only [sem, eval_closed (ℓ := ℓ) (ℓ' := ℓ') h]
  | const c us =>
    intro h
    simp only [over, Bool.and_eq_true, List.contains_iff_mem] at h
    simp only [sem, map_eval_closed (ℓ := ℓ) (ℓ' := ℓ') h.2, hC c h.1]
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro h
    simp only [over, Bool.and_eq_true] at h
    simp only [sem, ihf h.1, iha h.2]
  | letE A a b ihA iha ihb =>
    intro h
    simp only [over, Bool.and_eq_true] at h
    simp only [sem, ihA h.1.1, iha h.1.2, ihb h.2]

/-! ## A plain inductive type -/

/-- `f₁ → … → T`. -/
def ctorTy (S : Data) : List Fld → Expr
  | [] => nameE S.iT
  | f :: fs => .forallE (S.fldE f) (ctorTy S fs)

/-- The type has a recursive field. -/
def isRecD (S : Data) : Bool := S.ctors.any fun p => p.2.contains .self

def indInfo (S : Data) : IndInfo := ⟨0, 0, S.ctors.map Prod.fst, [S.iT], isRecD S, .succ .zero,
  match S.ctors with | [(_, fs)] => List.replicate fs.length false | _ => []⟩

def ctorDecls (S : Data) : Nat → List (Nat × List Fld) → List ConstInfo
  | _, [] => []
  | j, p :: ps => ⟨p.1, [], ctorTy S p.2, .ctor S.iT j 0 p.2.length⟩ :: ctorDecls S (j + 1) ps

/-- The declarations of a plain inductive type. -/
def decls (S : Data) : List ConstInfo :=
  ⟨S.iT, [], .sort (.succ .zero), .induct (indInfo S)⟩ :: (ctorDecls S 0 S.ctors ++ [⟨S.iRec, [1], S.recTy, .recursor S.info⟩])

/-- The names of a plain inductive type. -/
def names (S : Data) : List Nat := S.iT :: S.iRec :: S.ctors.map Prod.fst

/-- The constructor `j` after the arguments `ns`, with `k` more to come. -/
noncomputable def conV (S : Data) (j : Nat) : List Nat → Nat → M.V
  | ns, 0 => nu (S.con j ns)
  | ns, k + 1 => fn fun n : Nat => conV S j (ns ++ [n]) k

theorem el_conV (S : Data) (j : Nat) : ∀ (k : Nat) (ns : List Nat), M.El (conV S j ns k) (conT k)
  | 0, _ => el (T := Nat) _
  | k + 1, _ => el_fn (B := fun _ : Nat => conT k) fun _ => el_conV S j k _

theorem apps_conV (S : Data) (j : Nat) : ∀ (k : Nat) (ns as : List Nat), as.length = k → apps (M := M) (conV S j ns k) (as.map nu) = nu (S.con j (ns ++ as))
  | 0, ns, as, h => by obtain rfl := List.length_eq_zero_iff.1 h; rw [List.append_nil]; rfl
  | k + 1, ns, a :: as, h => by
    show apps (M.app (fn fun n : Nat => conV S j (ns ++ [n]) k) (c a)) (as.map nu) = _
    rw [app_fn, apps_conV S j k _ as (Nat.succ.inj h), List.append_assoc]; rfl

/-- What the names of a plain type stand for. -/
noncomputable def dataVal (S : Data) (h : S.ok = true) (i : Nat) (ns : List Nat) : Pt M :=
  if i = S.iT then (M.nat, M.U 1) else if i = S.iRec then S.recV h (ns.getD 0 0) else
    let j := S.ctors.findIdx fun p => p.1 == i
    let k := (S.ctors.getD j (0, [])).2.length
    (conV S j [] k, conT k)

/-- `C` with the names of `S`. -/
noncomputable def addData (C : Vals M) (S : Data) (h : S.ok = true) : Vals M :=
  { C with const := fun i ns => if i ∈ names S then dataVal S h i ns else C i ns }

theorem findIdx_nodup : ∀ {ps : List (Nat × List Fld)} {j : Nat} {p : Nat × List Fld}, (ps.map Prod.fst).Nodup → ps[j]? = some p →
    ps.findIdx (fun q => q.1 == p.1) = j
  | q :: ps, 0, p, _, h => by
    obtain rfl := Option.some.inj h
    simp [List.findIdx_cons]
  | q :: ps, j + 1, p, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hj : ps[j]? = some p := h
    have hne : (q.1 == p.1) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      exact hn.1 (e ▸ List.mem_map.2 ⟨p, List.mem_of_getElem? hj, rfl⟩)
    rw [List.findIdx_cons, hne, findIdx_nodup hn.2 hj]
    rfl

theorem addData_isData {C : Vals M} {S : Data} (h : S.ok = true) (hn : (names S).Nodup)
    (hf : ∀ p ∈ S.ctors, ∀ f ∈ p.2, ∀ i, f = .of i → i ∉ names S ∧ C i [] = (M.nat, M.U 1)) : IsData (addData C S h) S := by
  have hn' := hn
  simp only [names, List.nodup_cons, List.mem_cons, not_or] at hn'
  obtain ⟨⟨hTR, hTc⟩, hRc, hcs⟩ := hn'
  refine ⟨h, fun us => ?_, fun p hp f hf' i e => ?_, fun j p hp us => ?_, fun ns => ?_⟩
  · show (if S.iT ∈ names S then dataVal S h S.iT us else _) = _
    rw [ite_eq_left (by simp [names])]; simp [dataVal]
  · obtain ⟨h1, h2⟩ := hf p hp f hf' i e
    show (if i ∈ names S then _ else C i []) = _
    rw [ite_eq_right h1, h2]
  · have hm : p.1 ∈ S.ctors.map Prod.fst := List.mem_map.2 ⟨p, List.mem_of_getElem? hp, rfl⟩
    have e1 : p.1 ≠ S.iT := fun e => hTc (e ▸ hm)
    have e2 : p.1 ≠ S.iRec := fun e => hRc (e ▸ hm)
    have hv : (addData C S h) p.1 us = (conV S j [] p.2.length, conT p.2.length) := by
      show (if p.1 ∈ names S then dataVal S h p.1 us else _) = _
      rw [ite_eq_left (by simp [names, hm])]
      simp only [dataVal, e1, e2, ite_false, findIdx_nodup hcs hp, List.getD_eq_getElem?_getD, hp, Option.getD_some]
    rw [hv]
    exact ⟨rfl, el_conV S j _ _, fun as hl => apps_conV S j _ _ as hl⟩
  · show (if S.iRec ∈ names S then dataVal S h S.iRec ns else _) = _
    rw [ite_eq_left (by simp [names])]
    have : S.iRec ≠ S.iT := fun e => hTR e.symm
    simp [dataVal, this]

theorem ty_ctor {C : Vals M} {S : Data} (I : IsData C S) {p : Nat × List Fld} (hp : p ∈ S.ctors) {ℓ : Nat → Nat} {ρ : Nat → Pt M} :
    ∀ {fs : List Fld} {σ : List (Pt M)}, (∀ f ∈ fs, f ∈ p.2) → Ty M C ℓ ρ (ctorTy S fs) σ (conT fs.length)
  | [], _, _ => h_ty (Data.h_type I)
  | f :: fs, _, h => ty_pi (h_ty (Data.t_fld I hp (h f (by simp)))) fun _ _ => ty_ctor I hp fun g hg => h g (by simp [hg])

theorem ok_ctors {C : Vals M} {S : Data} (I : IsData C S) : ∀ {ps : List (Nat × List Fld)} {j : Nat}, (∀ i p, ps[i]? = some p → S.ctors[j + i]? = some p) →
    AllOk C (ctorDecls S j ps)
  | [], _, _ => trivial
  | p :: ps, j, h => by
    have hp : S.ctors[j]? = some p := h 0 p rfl
    refine ⟨⟨fun ns ℓ ρ _ => ?_, trivial⟩, ok_ctors I fun i q hq => by rw [Nat.add_right_comm]; exact h (i + 1) q hq⟩
    obtain ⟨e, he, _⟩ := I.ctor j p hp ns
    show Ty M C _ ρ (ctorTy S p.2) [] (C p.1 ns).2 ∧ M.El (C p.1 ns).1 (C p.1 ns).2
    exact ⟨e ▸ ty_ctor I (List.mem_of_getElem? hp) fun _ hf => hf, he⟩

/-- **The declarations of a plain type hold** of any values that are right about its names. -/
theorem ok_decls {C : Vals M} {S : Data} (I : IsData C S) : AllOk C (decls S) :=
  ⟨ok_type I, (ok_ctors I fun i p h => by rwa [Nat.zero_add]).append ⟨ok_rec I, trivial⟩⟩

/-! ## The grammar -/

/-- A level whose value is below `N` whatever its parameters are. -/
def Under (N : Nat) (u : Level) : Prop := ∀ ℓ, u.eval ℓ < N

/-- The names of `cs`. -/
def namesOf (cs : List ConstInfo) : List Nat := cs.map ConstInfo.name

/-! ## Nonrecursive types and structures -/

variable [CodeSets M]

namespace Family

noncomputable def value (S : Data) (X : Domains M) (i : Nat) (ns : List Nat) : Pt M :=
  if i = S.iT then (space S X, M.U 1)
  else if i = S.iRec then recursorV S X (ns.getD 0 0)
  else
    let j := S.ctors.findIdx fun p => p.1 == i
    constructorV S X j (S.fs j)

noncomputable def extend (C : Vals M) (S : Data) (X : Domains M) : Vals M where
  const := fun i ns => if i ∈ names S then value S X i ns else C i ns
  dom := fun i => if i = S.iT then space S X else C.dom i
  fld := fun s => if s = S.iT then fun i x => (fields (M := M) (S.fs 0).length x).getD i M.pt else C.fld s
  fty := fun s => if s = S.iT then fun i => ((S.fs 0).map X).getD i M.fa else C.fty s

theorem realizes {C : Vals M} {S : Data} {X : Domains M} (hn : (names S).Nodup)
    (hv : ∀ i ∈ names S, ∀ ns, C i ns = value S X i ns)
    (hf : ∀ p ∈ S.ctors, ∀ f ∈ p.2, (∃ i, f = .of i ∧ C i [] = (X f, M.U 1)) ∧ FieldSet M (X f)) :
    Realizes C S X := by
  simp only [names, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨hTR, hTc⟩, hRc, hcs⟩ := hn
  refine ⟨fun us => ?_, hf, fun j p hp us => ?_, fun ns => ?_⟩
  · rw [hv _ (by simp [names])]; simp [value]
  · have hm : p.1 ∈ S.ctors.map Prod.fst := List.mem_map.2 ⟨p, List.mem_of_getElem? hp, rfl⟩
    have e1 : p.1 ≠ S.iT := fun e => hTc (e ▸ hm)
    have e2 : p.1 ≠ S.iRec := fun e => hRc (e ▸ hm)
    rw [hv _ (by simp [names, hm])]
    simp only [value, e1, e2, ite_false, findIdx_nodup hcs hp, Data.fs, (Data.fs_get hp).2]
  · have : S.iRec ≠ S.iT := fun e => hTR e.symm
    rw [hv _ (by simp [names])]
    simp [value, this]

variable {S : Data} {X : Domains M} {C : Vals M}

theorem ty_ctor (I : Realizes C S X) {p : Field} (hp : p ∈ S.ctors) {ℓ : Nat → Nat} {ρ : Nat → Pt M} :
    ∀ {fs : List Fld} {σ : List (Pt M)}, (∀ f ∈ fs, f ∈ p.2) →
      Ty M C ℓ ρ (ctorTy S fs) σ (piN (fs.map X) (space S X))
  | [], _, _ => t_type I
  | f :: fs, _, h => ty_pi (t_fld I hp (h f (by simp))) fun _ _ => ty_ctor I hp fun g hg => h g (by simp [hg])

theorem ok_ctors (I : Realizes C S X) : ∀ {ps : List Field} {j : Nat},
    (∀ i p, ps[i]? = some p → S.ctors[j + i]? = some p) → AllOk C (ctorDecls S j ps)
  | [], _, _ => trivial
  | p :: ps, j, h => by
    have hp : S.ctors[j]? = some p := h 0 p rfl
    refine ⟨⟨fun ns ℓ ρ _ => ?_, trivial⟩, ok_ctors I fun i q hq => by rw [Nat.add_right_comm]; exact h (i + 1) q hq⟩
    show Ty M C _ ρ (ctorTy S p.2) [] (C p.1 ns).2 ∧ M.El (C p.1 ns).1 (C p.1 ns).2
    rw [I.ctor _ _ hp]
    exact ⟨ty_ctor I (List.mem_of_getElem? hp) (fun _ hf => hf), el_ctor hp⟩

theorem ok_decls (I : Realizes C S X) : AllOk C (decls S) := by
  refine ⟨⟨fun ns ℓ ρ _ => ?_, trivial⟩, (ok_ctors I fun i p h => by rwa [Nat.zero_add]).append ⟨ok_rec I, trivial⟩⟩
  show Ty M C _ ρ _ [] (C S.iT ns).2 ∧ M.El (C S.iT ns).1 (C S.iT ns).2
  rw [I.type]
  exact ⟨t_sort _, CodeSets.small _⟩

/-- Projections walk a telescope of closed, nondependent fields. -/
theorem walk (S : Data) (e : Expr) (bs : List Bool) :
    ∀ (fs : List Fld) (i j : Nat), projWalk S.iT e false bs i j (ctorTy S fs) = fs[i]?.map S.fldE := by
  have closed : ∀ (fs : List Fld) (i : Nat) (a : Expr), Expr.instAt i a (ctorTy S fs) = ctorTy S fs := by
    intro fs
    induction fs with
    | nil => intro _ _; rfl
    | cons f fs ih => intro i a; cases f <;> simp [ctorTy, Data.fldE, nameE, Expr.instAt, ih]
  intro fs
  induction fs with
  | nil => intro i j; cases i <;> rfl
  | cons f fs ih =>
    intro i j
    cases i with
    | zero => rfl
    | succ i => simp [ctorTy, projWalk, Expr.inst1, closed, ih]

omit [CodeSets M] in
theorem field_el {i : Nat} {f : Fld} : ∀ {xs : List M.V} {fs : List Fld},
    Els xs (fs.map X) → fs[i]? = some f → M.El (xs.getD i M.pt) (X f) := by
  induction i with
  | zero =>
    rintro xs (_ | ⟨a, fs⟩) hx hi
    · cases hi
    obtain rfl := Option.some.inj hi
    cases xs with
    | nil => exact hx.elim
    | cons => exact hx.1
  | succ i ih =>
    rintro xs (_ | ⟨a, fs⟩) hx hi
    · cases hi
    cases xs with
    | nil => exact hx.elim
    | cons => exact ih hx.2 hi

omit [CodeSets M] in
theorem field_den {ℓ : Nat → Nat} {ρ : Nat → Pt M} {i : Nat} {e : Expr} :
    ∀ {es : List Expr} {xs Ts : List M.V}, HsE C ℓ ρ [] es xs Ts → es[i]? = some e →
      Den M C ℓ ρ e [] (xs.getD i M.pt) (Ts.getD i M.fa) := by
  induction i with
  | zero =>
    rintro (_ | ⟨a, es⟩) xs Ts h hi
    · cases hi
    obtain rfl := Option.some.inj hi
    cases xs <;> cases Ts
    all_goals first | exact h.elim | exact h.1.1
  | succ i ih =>
    rintro (_ | ⟨a, es⟩) xs Ts h hi
    · cases hi
    cases xs <;> cases Ts
    all_goals first | exact h.elim | exact ih h.2 hi

end Family

/-- Every earlier inductive names a modeled field set. For a structure we
also retain its constructor lookup and the two projections of the model. -/
def Layout (C : Vals M) (cs : List ConstInfo) (s k : Nat) (info : IndInfo) : Prop :=
  ∃ (S : Data) (X : Family.Domains M) (fs : List Fld), s = S.iT ∧ info = indInfo S ∧ S.ctors = [(k, fs)] ∧
    Env.find? ⟨cs, none⟩ k = some ⟨k, [], ctorTy S fs, .ctor S.iT 0 0 fs.length⟩ ∧
    C.dom s = Family.space S X ∧
    C.fld s = (fun i x => (Family.fields (M := M) fs.length x).getD i M.pt) ∧
    C.fty s = (fun i => (fs.map X).getD i M.fa) ∧
    ∀ D : Vals M, (∀ i ∈ namesOf cs, ∀ ns, C i ns = D i ns) → Family.Realizes D S X

def Extra (C : Vals M) (cs : List ConstInfo) (ci : ConstInfo) : Prop :=
  ∀ info, ci.kind = .induct info →
    (∃ A, C ci.name [] = (A, M.U 1) ∧ FieldSet M A) ∧
    ∀ k, info.ctors = [k] → info.nindices = 0 → info.isRec = false → Layout C cs ci.name k info

theorem layout_of {C : Vals M} {cs : List ConstInfo} (ok : ∀ ci ∈ cs, Extra C cs ci)
    {s k : Nat} {info : IndInfo} (h : Env.structInfo? ⟨cs, none⟩ s = some (info, k)) : Layout C cs s k info := by
  unfold Env.structInfo? Env.indInfo? at h
  split at h
  · rename_i j hj
    split at hj
    · rename_i hf
      simp only [Option.some.injEq] at hj
      subst hj
      obtain ⟨hm, rfl⟩ := find_env hf
      split at h
      · rename_i hk
        split at h
        · rename_i hi
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact (ok _ hm _ rfl).2 _ hk hi.1 hi.2
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem preserve_extra {C D : Vals M} {cs before : List ConstInfo}
    (fresh : ∀ i ∈ namesOf cs, i ∉ namesOf before)
    (old : ∀ i ∈ namesOf cs, ∀ ns, C i ns = D i ns)
    (oldProj : ∀ i ∈ namesOf cs, C.dom i = D.dom i ∧ C.fld i = D.fld i ∧ C.fty i = D.fty i)
    {ci : ConstInfo} (hm : ci ∈ cs) (h : Extra C cs ci) : Extra D (before ++ cs) ci := by
  have hi : ci.name ∈ namesOf cs := List.mem_map.2 ⟨ci, hm, rfl⟩
  intro info he
  obtain ⟨⟨A, hA, hT⟩, hs⟩ := h info he
  refine ⟨⟨A, (old _ hi []).symm.trans hA, hT⟩, fun k hk hn hr => ?_⟩
  obtain ⟨S, X, fs, ht, hi', hc, hf, hd, hv, hty, hI⟩ := hs k hk hn hr
  obtain ⟨hdom, hfld, hfty⟩ := oldProj _ hi
  have keep : k ∈ namesOf cs := List.mem_map.2 ⟨_, (find_env hf).1, rfl⟩
  have skip : ∀ bs, k ∉ namesOf bs → Env.find? ⟨bs ++ cs, none⟩ k = Env.find? ⟨cs, none⟩ k := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons a bs ih =>
      simp only [namesOf, List.map_cons, List.mem_cons, not_or]
      intro hb
      simp only [Env.find?, List.cons_append, List.find?, beq_eq_false_iff_ne.2 (Ne.symm hb.1)]
      exact ih hb.2
  exact ⟨S, X, fs, ht, hi', hc, (skip _ (fresh _ keep)).trans hf, hdom.symm.trans hd, hfld.symm.trans hv,
    hfty.symm.trans hty, fun E hE => hI E fun i hi ns =>
      (old i hi ns).trans (hE i (by simp only [namesOf, List.map_append]; exact List.mem_append_right _ hi) ns)⟩

/-- All fields of a nonrecursive family refer to earlier modeled types.
The syntactic test examines the declaration kind, never the model. -/
def isTypeName (cs : List ConstInfo) (i : Nat) : Bool :=
  cs.any fun ci => ci.name == i && match ci.kind with | .induct _ => true | _ => false

def familyOk (cs : List ConstInfo) (S : Data) : Bool :=
  decide (names S).Nodup && (names S).all (fun i => !(namesOf cs).contains i) &&
    S.ctors.all (fun p => p.2.all fun | .of i => isTypeName cs i | .self => false) &&
    decide (AllShut (decls S))

/-- Conditions on a plain type over the declarations `cs`, `ds` being the names of the plain types among them: a decision. -/
def dataOk (cs : List ConstInfo) (ds : List Nat) (S : Data) : Bool :=
  S.ok && decide (names S).Nodup && (names S).all (fun i => !(namesOf cs).contains i) && S.others.all (fun i => ds.contains i) &&
    (isRecD S || decide (1 < S.n)) && decide (AllShut (decls S))

/-- **The grammar.** `cs` are declarations, newest first, and `ds` the types already represented by all natural numbers. -/
inductive Built (N : Nat) : List ConstInfo → List Nat → Prop where
  | nil : Built N [] []
  | data {cs : List ConstInfo} {ds : List Nat} (S : Data) : Built N cs ds → dataOk cs ds S = true → Built N (decls S ++ cs) (S.iT :: ds)
  | family {cs : List ConstInfo} {ds : List Nat} (S : Data) : Built N cs ds → familyOk cs S = true → Built N (decls S ++ cs) ds
  | defn {cs : List ConstInfo} {ds : List Nat} (i : Nat) (ty v : Expr) : Built N cs ds → (namesOf cs).contains i = false →
      over (namesOf cs) ty = true → over (namesOf cs) v = true → EqIn (Under N) ⟨⟨cs, none⟩, []⟩ [] v v ty →
      Built N (⟨i, [], ty, .defn v⟩ :: cs) ds
  | thm {cs : List ConstInfo} {ds : List Nat} (i : Nat) (ty v : Expr) : Built N cs ds → (namesOf cs).contains i = false →
      over (namesOf cs) ty = true → over (namesOf cs) v = true → EqIn (Under N) ⟨⟨cs, none⟩, []⟩ [] v v ty →
      Built N (⟨i, [], ty, .thm v⟩ :: cs) ds

/-! ## The model -/

/-- What is kept of an environment while names are added to it: its declarations hold of any values that agree with `C` on its names. -/
structure Stage (C : Vals M) (cs : List ConstInfo) (ds : List Nat) : Prop where
  shut : AllShut cs
  extra : ∀ ci ∈ cs, Extra C cs ci
  types : ∀ i ∈ ds, i ∈ namesOf cs ∧ C i [] = (M.nat, M.U 1)
  ok : ∀ C' : Vals M, (∀ i ∈ namesOf cs, ∀ ns, C i ns = C' i ns) → AllOk C' cs

noncomputable def Stage.model {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds) : EnvModel M ⟨cs, none⟩ :=
  ofEntries C h.shut (h.ok C fun _ _ _ => rfl)
    (by
      intro s us ps e i F ℓ ρ x A hp ht _ hx
      have hs : Env.structInfo? ⟨cs, none⟩ s ≠ none := fun he => by simp [projType, he] at hp
      obtain ⟨⟨info, k⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
      obtain ⟨S, X, fs, rfl, rfl, hc, hf, hd, hv, hty, hI⟩ := layout_of h.extra hs
      have I := hI C fun _ _ _ => rfl
      simp only [projType, hs, hf] at hp
      have hlen : us.length = 0 ∧ ps.length = 0 := by
        split at hp
        · assumption
        · contradiction
      obtain rfl := List.length_eq_zero_iff.mp hlen.1
      obtain rfl := List.length_eq_zero_iff.mp hlen.2
      change projWalk S.iT e false (indInfo S).fieldProp i 0 ((ctorTy S fs).instLevels [] []) = some F at hp
      rw [SemVmBookSound.instLevels_nil, Family.walk] at hp
      obtain ⟨f, hi, rfl⟩ := Option.map_eq_some_iff.mp hp
      have hk : (k, fs) ∈ S.ctors := by rw [hc]; exact List.mem_cons_self
      have ht' : A = Family.space S X := ty_unique ht (Family.t_type I)
      subst A
      obtain ⟨xs, hxs, _, hdec⟩ := (Family.product S X k fs hc
        (fun g hg => (I.field _ hk g hg).2) x).1 hx
      have hel := Family.field_el hxs hi
      refine ⟨_, _, Family.t_fld I hk (List.mem_of_getElem? hi), hel, fun e' d => ?_⟩
      exact .of ⟨x, by rw [hd]; exact d, by rw [hd]; exact hx, by rw [hv]; dsimp; rw [hdec],
        by rw [hty]; simp [List.getD_eq_getElem?_getD, hi], hel⟩)
    (by
      intro s info k i cus cargs f ℓ ρ v T hs hf d
      obtain ⟨S, X, fs, rfl, rfl, hc, _, hd, hv, hty, hI⟩ := layout_of h.extra hs
      rcases d with ⟨rfl, rfl⟩ | ⟨x, d, hx, rfl, rfl, _⟩
      · exact den_esc _ _
      rw [hd] at d hx
      have I := hI C fun _ _ _ => rfl
      have hp : S.ctors[0]? = some (k, fs) := by rw [hc]; rfl
      obtain ⟨xs, ha, rfl⟩ := Family.ctor_args I hp d hx
      change cargs[0 + i]? = some f at hf
      rw [Nat.zero_add] at hf
      rw [hv, hty]
      dsimp only
      rw [Family.fields_pack 0 (fun g hg => (I.field _ (List.mem_of_getElem? hp) g hg).2) ha.els]
      exact Family.field_den ha hf)

theorem induct_of_decls {S : Data} {ci : ConstInfo} (hm : ci ∈ decls S) {info : IndInfo}
    (he : ci.kind = .induct info) : ci.name = S.iT ∧ info = indInfo S := by
  have hc : ∀ (ps : List Family.Field) (j : Nat), ci ∈ ctorDecls S j ps → False := by
    intro ps
    induction ps with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      intro j h
      rcases List.mem_cons.mp h with rfl | h
      · cases he
      · exact ih _ h
  simp only [decls, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm | rfl
  · exact ⟨rfl, (ConstKind.induct.inj he).symm⟩
  · exact (hc _ _ hm).elim
  · cases he

theorem namesOf_decls (S : Data) (i : Nat) : i ∈ namesOf (decls S) ↔ i ∈ names S := by
  have h : ∀ (ps : List (Nat × List Fld)) (j : Nat), (ctorDecls S j ps).map ConstInfo.name = ps.map Prod.fst := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons p ps ih => intro j; simp [ctorDecls, ih]
  simp only [namesOf, decls, List.map_cons, List.map_append, h, List.map_nil, List.mem_cons, List.mem_append, names, List.not_mem_nil, or_false]
  constructor <;> (rintro (h | h | h) <;> simp [h])

theorem not_struct_decls {S : Data} (h : isRecD S = true ∨ 1 < S.n) : ∀ ci ∈ decls S, isStruct ci = false := by
  have hc : ∀ (ps : List (Nat × List Fld)) (j : Nat), ∀ ci ∈ ctorDecls S j ps, isStruct ci = false := by
    intro ps
    induction ps with
    | nil => intro _ _ h; cases h
    | cons p ps ih =>
      intro j ci hm
      rcases List.mem_cons.1 hm with rfl | hm
      · rfl
      · exact ih _ _ hm
  intro ci hm
  simp only [decls, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | hm | rfl
  · simp only [isStruct, indInfo, List.length_map, decide_eq_false_iff_not]
    rintro ⟨h1, _, h2⟩
    rcases h with h | h
    · rw [h] at h2; cases h2
    · have : S.ctors.length = 1 := h1
      have h : 1 < S.ctors.length := h
      omega
  · exact hc _ _ ci hm
  · rfl

theorem Stage.addData {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds) {S : Data} (hd : dataOk cs ds S = true) :
    ∃ C' : Vals M, Stage C' (decls S ++ cs) (S.iT :: ds) := by
  simp only [dataOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hd
  obtain ⟨⟨⟨⟨⟨hok, hnd⟩, hfr⟩, hot⟩, hst⟩, hsh⟩ := hd
  have fresh : ∀ i ∈ namesOf cs, i ∉ names S := fun i hi hS => by
    have := hfr i hS
    rw [← Bool.not_eq_true, List.contains_iff_mem] at this
    exact this hi
  have agree : ∀ i ∈ namesOf cs, ∀ ns, C i ns = KernelGrammar.addData C S hok i ns := fun i hi ns => (ite_eq_right (fresh i hi)).symm
  have I : IsData (KernelGrammar.addData C S hok) S := addData_isData hok hnd fun p hp f hf i e => by
    have hi := h.types i (hot i (List.mem_flatMap.2 ⟨p, hp, List.mem_filterMap.2 ⟨f, hf, by rw [e]⟩⟩))
    exact ⟨fresh i hi.1, hi.2⟩
  have app : ∀ i, i ∈ namesOf (decls S ++ cs) ↔ i ∈ names S ∨ i ∈ namesOf cs := fun i => by
    rw [← namesOf_decls]; simp only [namesOf, List.map_append, List.mem_append]
  refine ⟨KernelGrammar.addData C S hok, ?_, ?_, ?_, ?_⟩
  · intro ci hm
    exact (List.mem_append.1 hm).elim (hsh ci) (h.shut ci)
  · intro ci hm
    rcases List.mem_append.mp hm with hm | hm
    · intro info he
      have en := (induct_of_decls hm he).1
      refine ⟨⟨M.nat, en.symm ▸ I.type [], M.nat_U, fun _ e => e⟩, fun k hk hi hr => ?_⟩
      have no := not_struct_decls hst ci hm
      simp [isStruct, he, hk, hi, hr] at no
    · exact preserve_extra (before := decls S) (fun i hi hh => fresh i hi ((namesOf_decls _ _).mp hh))
        agree (fun _ _ => ⟨rfl, rfl, rfl⟩) hm (h.extra ci hm)
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨(app _).2 (.inl (by simp [names])), I.type []⟩
    · obtain ⟨h1, h2⟩ := h.types i hi
      exact ⟨(app _).2 (.inr h1), (agree i h1 []).symm.trans h2⟩
  · intro C' hC
    have I' : IsData C' S := by
      have k : ∀ i ∈ names S, ∀ ns, C' i ns = KernelGrammar.addData C S hok i ns := fun i hi ns => (hC i ((app i).2 (.inl hi)) ns).symm
      refine ⟨hok, fun us => (k _ (by simp [names]) us).trans (I.type us), fun p hp f hf i e => ?_, fun j p hp us => ?_,
        fun ns => (k _ (by simp [names]) ns).trans (I.recr ns)⟩
      · have hi := h.types i (hot i (List.mem_flatMap.2 ⟨p, hp, List.mem_filterMap.2 ⟨f, hf, by rw [e]⟩⟩))
        exact (hC i ((app i).2 (.inr hi.1)) []).symm.trans (I.fld p hp f hf i e)
      · rw [k p.1 (by simp only [names, List.mem_cons]; exact .inr (.inr (List.mem_map.2 ⟨p, List.mem_of_getElem? hp, rfl⟩))) us]
        exact I.ctor j p hp us
    exact (ok_decls I').append (h.ok C' fun i hi ns => (agree i hi ns).trans (hC i ((app i).2 (.inr hi)) ns))

theorem Stage.addFamily {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds)
    {S : Data} (hd : familyOk cs S = true) :
    ∃ C' : Vals M, Stage C' (decls S ++ cs) ds := by
  simp only [familyOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hn, hfr⟩, hfields⟩, hsh⟩ := hd
  have fresh : ∀ i ∈ namesOf cs, i ∉ names S := fun i hi hi' => by
    have := hfr i hi'
    rw [List.contains_iff_mem.2 hi] at this
    cases this
  let X : Family.Domains M := fun | .of i => (C i []).1 | .self => M.fa
  let C' := Family.extend C S X
  have old : ∀ i ∈ namesOf cs, ∀ ns, C i ns = C' i ns := fun i hi ns => (ite_eq_right (fresh i hi)).symm
  have app : ∀ i, i ∈ namesOf (decls S ++ cs) ↔ i ∈ names S ∨ i ∈ namesOf cs := fun i => by
    rw [← namesOf_decls]; simp only [namesOf, List.map_append, List.mem_append]
  have ok : ∀ D : Vals M, (∀ i ∈ namesOf (decls S ++ cs), ∀ ns, C' i ns = D i ns) → Family.Realizes D S X := by
    intro D agree
    refine Family.realizes hn (fun i hi ns => (agree i ((app _).2 (.inl hi)) ns).symm.trans (ite_eq_left hi)) ?_
    intro p hp f hf
    have good := hfields p hp f hf
    cases f with
    | self => cases good
    | of i =>
      change isTypeName cs i = true at good
      obtain ⟨ci, hm, hk⟩ := List.any_eq_true.mp good
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨rfl, hk⟩ := hk
      have hi : ci.name ∈ namesOf cs := List.mem_map.2 ⟨_, hm, rfl⟩
      split at hk
      · rename_i info e
        obtain ⟨A, ha, hs⟩ := (h.extra ci hm info e).1
        have eq := (old _ hi []).trans (agree _ ((app _).2 (.inr hi)) [])
        have hx : X (.of ci.name) = A := congrArg Prod.fst ha
        exact ⟨⟨ci.name, rfl, by rw [← eq, hx, ha]⟩, hx.symm ▸ hs⟩
      · cases hk
  have I := ok C' fun _ _ _ => rfl
  refine ⟨C', fun ci hm => (List.mem_append.mp hm).elim (hsh ci) (h.shut ci), ?_, ?_, ?_⟩
  · intro ci hm
    rcases List.mem_append.mp hm with hm | hm
    · intro info he
      obtain ⟨en, rfl⟩ := induct_of_decls hm he
      rw [en]
      refine ⟨⟨_, I.type [], Family.fieldSet S X⟩, fun k hk _ _ => ?_⟩
      have hc : ∃ fs, S.ctors = [(k, fs)] := by
        change S.ctors.map Prod.fst = [k] at hk
        cases hcs : S.ctors with
        | nil => simp [hcs] at hk
        | cons p ps =>
          simp [hcs] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact ⟨p.2, rfl⟩
      obtain ⟨fs, hc⟩ := hc
      have ne : S.iT ≠ k := by
        simp [names, hc] at hn
        exact hn.1.2
      refine ⟨S, X, fs, rfl, rfl, hc, ?_, ?_, ?_, ?_, ok⟩
      · simp [Env.find?, decls, ctorDecls, hc, ne]
      · simp [C', Family.extend]
      · simp [C', Family.extend, Data.fs, hc]
      · simp [C', Family.extend, Data.fs, hc]
    · refine preserve_extra (before := decls S) (fun i hi hh => fresh i hi ((namesOf_decls _ _).mp hh))
        old ?_ hm (h.extra ci hm)
      intro i hi
      have ne : i ≠ S.iT := fun e => fresh i hi (by rw [e]; exact List.mem_cons_self)
      simp [C', Family.extend, ne]
  · intro i hi
    obtain ⟨hi, hv⟩ := h.types i hi
    exact ⟨(app i).2 (.inr hi), (old i hi []).symm.trans hv⟩
  · intro D hD
    exact (Family.ok_decls (ok D hD)).append
      (h.ok D fun i hi ns => (old i hi ns).trans (hD i ((app _).2 (.inr hi)) ns))

/-- A value for a new name. -/
theorem Stage.addValue {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds) {i : Nat} {ty v : Expr} {kd : ConstKind}
    (hk : kd = .defn v ∨ kd = .thm v) (hf : (namesOf cs).contains i = false) (hty : over (namesOf cs) ty = true) (hv : over (namesOf cs) v = true)
    (d : EqIn (Under N) ⟨⟨cs, none⟩, []⟩ [] v v ty) : ∃ C' : Vals M, Stage C' (⟨i, [], ty, kd⟩ :: cs) ds := by
  have hf : i ∉ namesOf cs := fun hi => by rw [List.contains_iff_mem.2 hi] at hf; cases hf
  let ℓ₀ : Nat → Nat := fun _ => 0
  let ρ₀ : Nat → Pt M := fun _ => (M.pt, M.tr)
  obtain ⟨⟨sv, _, sty⟩, hd⟩ := eqIn_sound h.model (ℓ := ℓ₀) (fun u hu => hu ℓ₀) d trivial
  obtain ⟨T, x, hT, hx, _, hel⟩ := hd ρ₀ (by simp [Sat])
  let C' : Vals M := { C with const := fun c ns => if c = i then (x, T) else C c ns }
  have old : ∀ c ∈ namesOf cs, ∀ ns, C c ns = C' c ns := fun c hc ns => (ite_eq_right fun e : c = i => hf (e ▸ hc)).symm
  have closed : ∀ {e : Expr}, Sc (ids []) 0 e → over (namesOf cs) e = true → KernelData.shut e = true := fun {e} s o => by
    have r : ∀ {e : Expr} {n : Nat}, Sc (ids []) n e → e.bvarRange ≤ n ∧ e.hasFVar = false := by
      intro e
      induction e with
      | bvar j => intro n s; exact ⟨s, rfl⟩
      | fvar y => intro n s; obtain ⟨_, hm, _⟩ := s; cases hm
      | sort _ | const _ _ | lit _ => intro n _; exact ⟨Nat.zero_le _, rfl⟩
      | app f a ihf iha =>
        intro n s
        simp only [Expr.bvarRange, Expr.hasFVar, (ihf s.1).2, (iha s.2).2, Bool.or_false, and_true]
        exact Nat.max_le.2 ⟨(ihf s.1).1, (iha s.2).1⟩
      | lam f a ihf iha | forallE f a ihf iha =>
        intro n s
        simp only [Expr.bvarRange, Expr.hasFVar, (ihf s.1).2, (iha s.2).2, Bool.or_false, and_true]
        have := (iha s.2).1
        exact Nat.max_le.2 ⟨(ihf s.1).1, by omega⟩
      | letE A a b ihA iha ihb =>
        intro n s
        simp only [Expr.bvarRange, Expr.hasFVar, (ihA s.1).2, (iha s.2.1).2, (ihb s.2.2).2, Bool.or_false, and_true]
        have := (ihb s.2.2).1
        exact Nat.max_le.2 ⟨Nat.max_le.2 ⟨(ihA s.1).1, (iha s.2.1).1⟩, by omega⟩
      | proj _ _ e ih => intro n s; exact ih s
    have := r s
    simp [KernelData.shut, this.2, Nat.le_zero.1 this.1]
  refine ⟨C', ?_, ?_, ?_, ?_⟩
  · intro ci hm
    rcases List.mem_cons.1 hm with rfl | hm
    · refine ⟨closed sty hty, fun e he => ?_⟩
      obtain rfl : e = v := by rcases hk with rfl | rfl <;> simpa [bodies] using he
      exact closed sv hv
    · exact h.shut ci hm
  · intro ci hm
    rcases List.mem_cons.1 hm with rfl | hm
    · intro info he
      rcases hk with rfl | rfl <;> cases he
    · exact preserve_extra (before := [⟨i, [], ty, kd⟩])
        (fun c hc => by simp [namesOf]; exact fun e => hf (e ▸ hc))
        old (fun _ _ => ⟨rfl, rfl, rfl⟩) hm (h.extra ci hm)
  · intro c hc
    obtain ⟨h1, h2⟩ := h.types c hc
    exact ⟨List.mem_cons_of_mem _ h1, (old c h1 []).symm.trans h2⟩
  · intro D hD
    have hDC : ∀ c ∈ namesOf cs, ∀ ns, C c ns = D c ns := fun c hc ns => (old c hc ns).trans (hD c (List.mem_cons_of_mem _ hc) ns)
    have hi : ∀ ns, D i ns = (x, T) := fun ns => (hD i List.mem_cons_self ns).symm.trans (ite_eq_left rfl)
    refine ⟨⟨fun ns ℓ ρ _ => ?_, ?_⟩, h.ok D hDC⟩
    · show Ty M D _ ρ ty [] (D i ns).2 ∧ M.El (D i ns).1 (D i ns).2
      rw [hi]
      refine ⟨?_, hel⟩
      show (sem M D _ ρ ty).2 [] T
      rw [← sem_over (ℓ := ℓ₀) (ρ := ρ₀) hDC hty]; exact hT
    · rcases hk with rfl | rfl
      · intro ns ℓ ρ _
        show Den M D _ ρ v [] (D i ns).1 (D i ns).2
        rw [hi]
        show (sem M D _ ρ v).1 [] x T
        rw [← sem_over (ℓ := ℓ₀) (ρ := ρ₀) hDC hv]; exact hx
      · trivial

theorem Built.stage (M : SetModel.{w} N) [CodeSets M] {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) : ∃ C : Vals M, Stage C cs ds := by
  induction h with
  | nil =>
    exact ⟨{ const := fun _ _ => (M.pt, M.tr) }, ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => trivial⟩⟩
  | data S _ hd ih => obtain ⟨C, h⟩ := ih; exact h.addData hd
  | family S _ hd ih => obtain ⟨C, h⟩ := ih; exact h.addFamily hd
  | defn i ty v _ hf ht hv d ih => obtain ⟨C, h⟩ := ih; exact h.addValue (.inl rfl) hf ht hv d
  | thm i ty v _ hf ht hv d ih => obtain ⟨C, h⟩ := ih; exact h.addValue (.inr rfl) hf ht hv d

/-- A single assignment simultaneously validates all entries and realizes
the projections of every structure, including earlier structures. -/
theorem built_entries (M : SetModel.{w} N) [CodeSets M] {cs : List ConstInfo} {ds : List Nat}
    (h : Built N cs ds) : ∃ C : Vals M, AllOk C cs ∧ ∀ ci ∈ cs, Extra C cs ci := by
  obtain ⟨C, st⟩ := h.stage M
  exact ⟨C, st.ok C (fun _ _ _ => rfl), st.extra⟩

/-- **Every environment of the grammar has a model**, in a set model with small subsets of the numbers. -/
theorem built_model (M : SetModel.{w} N) [CodeSets M] {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) : Nonempty (EnvModel M ⟨cs, none⟩) :=
  let ⟨_, s⟩ := h.stage M; ⟨s.model⟩

/-- **No derivation below `N` over an environment of the grammar proves `∀ P : Prop, P`.** -/
theorem built_consistent (M : SetModel.{w} N) [CodeSets M] (hN : 0 < N) {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) (lps : List Nat) :
    ¬ ∃ pf, EqIn (Below N) ⟨⟨cs, none⟩, lps⟩ [] pf pf KernelPreludeModel.falseE :=
  let ⟨E⟩ := built_model M h; KernelPreludeModel.falseE_no_proof E hN lps

/-! ## An accepted run -/

section Receiver
open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.ZkLean.SemVmBook PanZk.ZkLean.SemVmBookSound PanZk.ZkLean.HolographicEnv

/-- **An accepted run over an environment of the grammar at `∀ P : Prop, P` exhibits a hash event.** The receiver computed the settled root from
entries that pass its check and from the goal. Nothing is assumed of sets: the model is `KernelSets.threeUniverses`. -/
theorem receiver_refutes {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem zkLeanSemBook mem (SemSponge H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) {cs : List ConstInfo} {ds : List Nat} (hB : Built 3 cs ds)
    (env₀ env₁ : Env) (entries : List EnvEntry) (hE : entriesOk ⟨cs, none⟩ entries = true)
    (hS : readHash4 mem rec.ret = settledRoot H (holographicEnvRoot H env₀ entries) (tableDepth entries.length)
      (holographicGoalHash H env₁ KernelPreludeModel.falseE) rec.arg1) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge zkLeanSemBook mem H x rec) ∧
      HashEvent H (fun x => x ∈ blocks ∨ x ∈ statementBlocks H env₀ env₁ entries KernelPreludeModel.falseE rec.arg1) := by
  obtain ⟨blocks, hq, h⟩ := receiver_sound hsem hentry hok ⟨cs, none⟩ env₀ env₁ entries hE KernelPreludeModel.falseE
    (by simp [KernelPreludeModel.falseE, exprBounded64, levelBounded64]) hS
  exact ⟨blocks, hq, h.resolve_right (built_consistent KernelSets.threeUniverses (by decide) hB [])⟩

end Receiver

/-! ## Certificates give the derivations -/

/-- A closed level below `N`. -/
def underB (N : Nat) (u : Level) : Bool := u.paramsIn [] && decide (u.eval (fun _ => 0) < N)

theorem under_of {u : Level} (h : underB N u = true) : Under N u := fun ℓ => by
  simp only [underB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [eval_closed (ℓ' := fun _ => 0) h.1]; exact h.2

/-- A certificate that the checker accepts and that types only closed sorts below `N` gives the derivation a step asks for. -/
theorem derivation_of_cert {T : TCtx} {t : TyCert} {v ty : Expr} (hs : sortsT (underB N) t = true) (h : checkTy T [] t = some (v, ty)) :
    EqIn (Under N) T [] v v ty := (checkTy_in T [] t v ty hs h).mono fun _ hu => under_of hu

/-! ## An environment of the grammar -/

local notation "L" => Expr.lam
local notation "Pi" => Expr.forallE
local notation "v" => Expr.bvar
local infixl:90 " ⬝ " => Expr.app

/-- `Nat`: `1`, with `2` and `3`, and the recursor `4`. -/
def natD : Data := ⟨1, 4, 1, [(2, []), (3, [.self])]⟩
/-- Lists of numbers: `5`, with `6` and `7`, and the recursor `8`. -/
def listD : Data := ⟨5, 8, 1, [(6, []), (7, [.of 1, .self])]⟩

def natE : Expr := nameE 1
def listE : Expr := nameE 5

def cs₀ : List ConstInfo := decls listD ++ (decls natD ++ [])

/-- `append xs ys`, by the recursor on `xs`. -/
def appendTy : Expr := Pi listE (Pi listE listE)
def appendV : Expr :=
  L listE (L listE (.const 8 [.succ .zero] ⬝ L listE listE ⬝ v 0 ⬝ L natE (L listE (L listE (nameE 7 ⬝ v 2 ⬝ v 0))) ⬝ v 1))
def cs₁ : List ConstInfo := ⟨9, [], appendTy, .defn appendV⟩ :: cs₀

/-- `append (cons n nil) ys = cons n ys`, equality being that of every predicate. -/
def stepTy : Expr := Pi natE (Pi listE (Pi (Pi listE (.sort .zero)) (Pi (v 0 ⬝ (nameE 9 ⬝ (nameE 7 ⬝ v 2 ⬝ nameE 6) ⬝ v 1)) (v 1 ⬝ (nameE 7 ⬝ v 3 ⬝ v 2)))))
def stepV : Expr := L natE (L listE (L (Pi listE (.sort .zero)) (L (v 0 ⬝ (nameE 9 ⬝ (nameE 7 ⬝ v 2 ⬝ nameE 6) ⬝ v 1)) (v 0))))
def cs₂ : List ConstInfo := ⟨10, [], stepTy, .thm stepV⟩ :: cs₁

def certOf (cs : List ConstInfo) (ty e : Expr) : TyCert := ((Prover.valueC ⟨cs, none⟩ [] 60 ty e).map (·.cval)).getD (.lit 0)

theorem append_cert : sortsT (underB 3) (certOf cs₀ appendTy appendV) = true ∧
    checkTy ⟨⟨cs₀, none⟩, []⟩ [] (certOf cs₀ appendTy appendV) = some (appendV, appendTy) := by decide +kernel
theorem step_cert : sortsT (underB 3) (certOf cs₁ stepTy stepV) = true ∧
    checkTy ⟨⟨cs₁, none⟩, []⟩ [] (certOf cs₁ stepTy stepV) = some (stepV, stepTy) := by decide +kernel

/-- The input declaration is independent of any certificate search. -/
def block (S : Data) : IndBlock :=
  ⟨[], 0, [⟨S.iT, .sort (.succ .zero), S.ctors.map fun p => (p.1, ctorTy S p.2), S.iRec⟩]⟩

/-- The grammar checker runs the ordinary declaration checker with the supplied
certificate. It additionally checks that the emitted entries are the canonical
closed telescope, constructors and recursor of this grammar. -/
def checkPlain (cs : List ConstInfo) (ds : List Nat) (S : Data) (cert : IndDeclCert) :
    Option (Env × List Nat) := do
  let env ← checkDecl ⟨cs, none⟩ (.induct (block S)) (.ind cert)
  guard (env = ⟨decls S ++ cs, none⟩)
  if dataOk cs ds S then some (env, S.iT :: ds)
  else if familyOk cs S then some (env, ds)
  else none

/-- Every accepted extension carries the actual output of synthesis, has a
model, and validates all its constructors and every iota rule in that model. -/
theorem checkPlain_sound (M : SetModel.{w} N) [CodeSets M] {cs : List ConstInfo} {ds ds' : List Nat}
    (h : Built N cs ds) {S : Data} {cert : IndDeclCert} {env : Env}
    (ok : checkPlain cs ds S cert = some (env, ds')) :
    checkDecl ⟨cs, none⟩ (.induct (block S)) (.ind cert) = some env ∧
    synthBlock ⟨cs, none⟩ (block S) cert.synth = some (decls S) ∧
    Built N env.consts ds' ∧ ∃ E : EnvModel M env,
      AllOk E.C (ctorDecls S 0 S.ctors) ∧
      EntryOk E.C ⟨S.iRec, [1], S.recTy, .recursor S.info⟩ ∧
      ∀ rule ∈ S.info.rules, RuleOk E.C S.iRec [1] S.info rule := by
  cases hc : checkDecl ⟨cs, none⟩ (.induct (block S)) (.ind cert) with
  | none => simp [checkPlain, hc] at ok
  | some got =>
    by_cases he : got = ⟨decls S ++ cs, none⟩
    · subst got
      have hstep : env = ⟨decls S ++ cs, none⟩ ∧ Built N (decls S ++ cs) ds' := by
        by_cases hd : dataOk cs ds S = true
        · simp [checkPlain, hc, hd] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact ⟨rfl, .data S h hd⟩
        · by_cases hf : familyOk cs S = true
          · simp [checkPlain, hc, hd, hf] at ok
            obtain ⟨rfl, rfl⟩ := ok
            exact ⟨rfl, .family S h hf⟩
          · simp [checkPlain, hc, hd, hf] at ok
      obtain ⟨rfl, hb⟩ := hstep
      obtain ⟨es, hs, eq, _⟩ := checkDecl_induct _ _ _ _ hc
      have e : decls S ++ cs = es ++ cs := congrArg Env.consts eq
      have esEq := List.append_cancel_right e
      subst es
      obtain ⟨C, st⟩ := hb.stage M
      have valid := st.ok C (fun _ _ _ => rfl)
      have hrec : EntryOk C ⟨S.iRec, [1], S.recTy, .recursor S.info⟩ :=
        valid.get (by simp [decls])
      refine ⟨rfl, hs, hb, st.model, ?_, hrec, hrec.2⟩
      have of_mem : ∀ xs : List ConstInfo, (∀ ci ∈ xs, EntryOk C ci) → AllOk C xs := by
        intro xs
        induction xs with
        | nil => exact fun _ => trivial
        | cons ci xs ih => exact fun g => ⟨g _ List.mem_cons_self, ih fun c hm => g c (List.mem_cons_of_mem _ hm)⟩
      exact of_mem _ fun ci hm => valid.get (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
    · simp [checkPlain, hc, he, guard] at ok
      change none = some (env, ds') at ok
      cases ok

/-- Search is used only by these fixtures. -/
def runPlain (cs : List ConstInfo) (ds : List Nat) (S : Data) : Option (Env × List Nat) :=
  (Prover.indC ⟨cs, none⟩ 60 (block S) (Prover.noSteps (block S))).bind (checkPlain cs ds S)

def boolD : Data := ⟨11, 14, 2, [(12, []), (13, [])]⟩
def unitD : Data := ⟨15, 17, 1, [(16, [])]⟩
def emptyD : Data := ⟨18, 19, 0, []⟩
def recordD : Data := ⟨20, 22, 0, [(21, [.of 11, .of 1, .of 15])]⟩
def types₁ := decls boolD ++ cs₀
def types₂ := decls unitD ++ types₁
def types₃ := decls emptyD ++ types₂
def types₄ := decls recordD ++ types₃

set_option maxHeartbeats 4000000 in
theorem families_checked :
    runPlain [] [] natD = some (⟨decls natD, none⟩, [1]) ∧
    runPlain (decls natD) [1] listD = some (⟨cs₀, none⟩, [5, 1]) ∧
    runPlain cs₀ [5, 1] boolD = some (⟨types₁, none⟩, [5, 1]) ∧
    runPlain types₁ [5, 1] unitD = some (⟨types₂, none⟩, [5, 1]) ∧
    runPlain types₂ [5, 1] emptyD = some (⟨types₃, none⟩, [5, 1]) ∧
    runPlain types₃ [5, 1] recordD = some (⟨types₄, none⟩, [5, 1]) ∧
    runPlain types₄ [5, 1] recordD = none ∧
    projType ⟨types₄, none⟩ 20 [] [] (.bvar 0) 1 = some (nameE 1) ∧
    projType ⟨types₄, none⟩ 20 [] [] (.bvar 0) 3 = none := by decide +kernel

theorem families_built : Built 3 types₄ [5, 1] := by
  have h₀ : Built 3 cs₀ [5, 1] := .data listD (.data natD .nil (by decide +kernel)) (by decide +kernel)
  have h₁ : Built 3 types₁ [5, 1] := .family boolD h₀ (by decide +kernel)
  have h₂ : Built 3 types₂ [5, 1] := .family unitD h₁ (by decide +kernel)
  have h₃ : Built 3 types₃ [5, 1] := .family emptyD h₂ (by decide +kernel)
  exact .family recordD h₃ (by decide +kernel)

theorem families_consistent :
    ¬ ∃ pf, EqIn (Below 3) ⟨⟨types₄, none⟩, []⟩ [] pf pf KernelPreludeModel.falseE :=
  built_consistent KernelSets.threeUniverses (by decide) families_built []

#assert_std_axioms checkPlain_sound families_checked families_built families_consistent

/-- What the declaration checker makes of the plain type `S`, with the certificate that the search finds. -/
def admit (S : Data) (env : Env) : Option Env :=
  let blk := block S
  (Prover.indC env 60 blk (Prover.noSteps blk)).bind fun c => checkDecl env (.induct blk) (.ind c)

/-- The declaration checker, with its own synthesis of the recursors, writes the declarations of `cs₀`. -/
theorem example_checked : ((admit natD Env.empty).bind (admit listD)) = some ⟨cs₀, none⟩ := by decide +kernel

/-- **An instance**: numbers, lists of them, `append` by recursion, and a theorem that computes with it. -/
theorem example_built : Built 3 cs₂ [5, 1] := by
  have h₀ : Built 3 cs₀ [5, 1] := .data listD (.data natD .nil (by decide +kernel)) (by decide +kernel)
  have h₁ : Built 3 cs₁ [5, 1] := .defn 9 appendTy appendV h₀ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (derivation_of_cert append_cert.1 append_cert.2)
  exact .thm 10 stepTy stepV h₁ (by decide +kernel) (by decide +kernel) (by decide +kernel) (derivation_of_cert step_cert.1 step_cert.2)

theorem example_consistent : ¬ ∃ pf, EqIn (Below 3) ⟨⟨cs₂, none⟩, []⟩ [] pf pf KernelPreludeModel.falseE :=
  built_consistent KernelSets.threeUniverses (by decide) example_built []

#assert_std_axioms built_entries built_model built_consistent receiver_refutes derivation_of_cert example_checked example_built example_consistent

end PanZk.ZkLean.KernelGrammar
