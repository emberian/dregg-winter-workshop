-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.KernelEntries
import PanZk.ZkLean.KernelPreludeConsistency
import PanZk.ZkLean.KernelSets
import PanZk.ZkLean.HolographicEnv

/-!
# PanZk.ZkLean.KernelGrammar — a set model of every environment that a grammar of declarations builds

`Built N cs` says that the declarations `cs`, newest first, come from the empty environment by steps of three kinds:

* a plain inductive type `S : Data`: the type, its constructors and its recursor, as `Data.decls` writes them. It has at least one
  constructor without fields or without recursive ones, each field is of the type itself or of a plain type declared before, and it is not a
  structure (two constructors, or a recursive field);
* a definition or a theorem without universe parameters, whose value has a derivation at its type over the declarations before it, in which
  the levels of the sorts that are typed are below `N`.

`built_model` gives a set model with `N` universes of every such environment, with nothing to prove for the environment at hand.
So no derivation below `N` over it proves `∀ P : Prop, P` (`built_consistent`), and an accepted run of the certificate checker at that goal exhibits a
hash event (`receiver_refutes`), three universes being there without hypothesis (`KernelSets.threeUniverses`).

**Outside the grammar**: types with parameters or indices, mutual and nested ones, inductive propositions (`Eq`, `And`, `Exists`), structures and
their projections, `Nat` literals, and declarations with universe parameters other than recursors. `KernelPreludeModel` and
`VaultFloorModel` give models of environments with some of these, one environment at a time. That `checkDecl` writes the declarations of a
plain type as `Data.decls` does is decided for the example here (`example_checked`) and not proved for all.
-/

namespace PanZk.ZkLean.KernelGrammar

open PanZk.ZkLean PanZk.ZkLean.KernelData
open PanZk.ZkLean.KernelModel hiding val entries constVal
open PanZk.ZkLean.KernelConsistency (Below)
open Rep

set_option autoImplicit false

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

def indInfo (S : Data) : IndInfo := ⟨0, 0, S.ctors.map Prod.fst, [S.iT], isRecD S, .succ .zero, []⟩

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
  { const := fun i ns => if i ∈ names S then dataVal S h i ns else C i ns }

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

/-- Conditions on a plain type over the declarations `cs`, `ds` being the names of the plain types among them: a decision. -/
def dataOk (cs : List ConstInfo) (ds : List Nat) (S : Data) : Bool :=
  S.ok && decide (names S).Nodup && (names S).all (fun i => !(namesOf cs).contains i) && S.others.all (fun i => ds.contains i) &&
    (isRecD S || decide (1 < S.n)) && decide (AllShut (decls S))

/-- **The grammar.** `cs` are declarations, newest first, and `ds` the names of the plain inductive types among them. -/
inductive Built (N : Nat) : List ConstInfo → List Nat → Prop where
  | nil : Built N [] []
  | data {cs : List ConstInfo} {ds : List Nat} (S : Data) : Built N cs ds → dataOk cs ds S = true → Built N (decls S ++ cs) (S.iT :: ds)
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
  plain : ∀ ci ∈ cs, isStruct ci = false
  types : ∀ i ∈ ds, i ∈ namesOf cs ∧ C i [] = (M.nat, M.U 1)
  ok : ∀ C' : Vals M, (∀ i ∈ namesOf cs, ∀ ns, C i ns = C' i ns) → AllOk C' cs

/-- No declaration of `cs` is a structure, so nothing has projections. -/
theorem no_struct {cs : List ConstInfo} (h : ∀ ci ∈ cs, isStruct ci = false) (s : Nat) : Env.structInfo? ⟨cs, none⟩ s = none := by
  cases e : Env.structInfo? ⟨cs, none⟩ s with
  | none => rfl
  | some p =>
    obtain ⟨ci, hm, _, hs⟩ := struct_env (env := ⟨cs, none⟩) (s := s) (info := p.1) (k := p.2) e
    rw [h ci hm] at hs; cases hs

noncomputable def Stage.model {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds) : EnvModel M ⟨cs, none⟩ :=
  ofEntries C h.shut (h.ok C fun _ _ _ => rfl)
    (fun s us ps e i F ℓ ρ x S hp => by simp [projType, no_struct h.plain s] at hp)
    (fun s info k i cus cargs f ℓ ρ v T hs => by simp [no_struct h.plain s] at hs)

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
    exact (List.mem_append.1 hm).elim (not_struct_decls hst ci) (h.plain ci)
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

/-- A value for a new name. -/
theorem Stage.addValue {C : Vals M} {cs : List ConstInfo} {ds : List Nat} (h : Stage C cs ds) {i : Nat} {ty v : Expr} {kd : ConstKind}
    (hk : kd = .defn v ∨ kd = .thm v) (hf : (namesOf cs).contains i = false) (hty : over (namesOf cs) ty = true) (hv : over (namesOf cs) v = true)
    (d : EqIn (Under N) ⟨⟨cs, none⟩, []⟩ [] v v ty) : ∃ C' : Vals M, Stage C' (⟨i, [], ty, kd⟩ :: cs) ds := by
  have hf : i ∉ namesOf cs := fun hi => by rw [List.contains_iff_mem.2 hi] at hf; cases hf
  let ℓ₀ : Nat → Nat := fun _ => 0
  let ρ₀ : Nat → Pt M := fun _ => (M.pt, M.tr)
  obtain ⟨⟨sv, _, sty⟩, hd⟩ := eqIn_sound h.model (ℓ := ℓ₀) (fun u hu => hu ℓ₀) d trivial
  obtain ⟨T, x, hT, hx, _, hel⟩ := hd ρ₀ (by simp [Sat])
  let C' : Vals M := { const := fun c ns => if c = i then (x, T) else C c ns }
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
    · rcases hk with rfl | rfl <;> rfl
    · exact h.plain ci hm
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

theorem Built.stage (M : SetModel.{w} N) {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) : ∃ C : Vals M, Stage C cs ds := by
  induction h with
  | nil =>
    exact ⟨{ const := fun _ _ => (M.pt, M.tr) }, ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ => trivial⟩⟩
  | data S _ hd ih => obtain ⟨C, h⟩ := ih; exact h.addData hd
  | defn i ty v _ hf ht hv d ih => obtain ⟨C, h⟩ := ih; exact h.addValue (.inl rfl) hf ht hv d
  | thm i ty v _ hf ht hv d ih => obtain ⟨C, h⟩ := ih; exact h.addValue (.inr rfl) hf ht hv d

/-- **Every environment of the grammar has a model**, in any set model with `N` universes. -/
theorem built_model (M : SetModel.{w} N) {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) : Nonempty (EnvModel M ⟨cs, none⟩) :=
  let ⟨_, s⟩ := h.stage M; ⟨s.model⟩

/-- **No derivation below `N` over an environment of the grammar proves `∀ P : Prop, P`.** -/
theorem built_consistent (M : SetModel.{w} N) (hN : 0 < N) {cs : List ConstInfo} {ds : List Nat} (h : Built N cs ds) (lps : List Nat) :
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

/-- What the declaration checker makes of the plain type `S`, with the certificate that the search finds. -/
def admit (S : Data) (env : Env) : Option Env :=
  let blk : IndBlock := ⟨[], 0, [⟨S.iT, .sort (.succ .zero), S.ctors.map fun p => (p.1, ctorTy S p.2), S.iRec⟩]⟩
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

#assert_std_axioms built_model built_consistent receiver_refutes derivation_of_cert example_checked example_built example_consistent

end PanZk.ZkLean.KernelGrammar
