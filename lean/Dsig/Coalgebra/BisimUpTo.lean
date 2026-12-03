import Dsig.Piop.Ir

/-! Finite branching is local. The carrier itself need not be finite.
A certificate lists generating pairs and optional transitivity cuts. The
checker verifies one-step obligations only at generators. Cuts can share
earlier cuts and have no transition obligations of their own. -/
namespace Dsig.Coalgebra

open Dsig.Piop
set_option autoImplicit false

structure Pointed (F : Type → Type) (S : Type) where
  initial : S
  out : S → F S

structure View (E S : Type) where
  final : Bool
  edges : List (E × S)

def View.relabel {E S T : Type} (f : S → T) (v : View E S) : View E T :=
  ⟨v.final, v.edges.map (fun (e,s) => (e, f s))⟩

instance {E : Type} : Functor (View E) where map := View.relabel

instance {E : Type} : LawfulFunctor (View E) where
  map_const := rfl
  id_map v := by cases v; simp [Functor.map, View.relabel]
  comp_map g h v := by cases v; simp [Functor.map, View.relabel, List.map_map, Function.comp_def]

abbrev Machine (E S : Type) := Pointed (View E) S

variable {E S T : Type}

def dfa (start : S) (alphabet : List E) (step : S → E → S)
    (final : S → Bool) : Machine E S :=
  ⟨start, fun s => ⟨final s, alphabet.map fun e => (e, step s e)⟩⟩

def mealy {O : Type} (start : S) (alphabet : List E) (step : S → E → O × S) :
    Machine (E × O) S :=
  ⟨start, fun s => ⟨true, alphabet.map fun e => ((e, (step s e).1), (step s e).2)⟩⟩

/-- Edges enter safe successors only. An unsafe starting world admits no
nonempty safe prefix and fails the terminal observation. -/
def safetyMonitor (start : S) (succ : S → List (E × S)) (safe : S → Bool) : Machine E S :=
  ⟨start, fun s => ⟨safe s, if safe s then (succ s).filter (fun t => safe t.2) else []⟩⟩

def Admits (out : S → View E S) (observeFinal : Bool) (s : S) : List E → Prop
  | [] => observeFinal = true → (out s).final = true
  | e :: es => ∃ t, (e,t) ∈ (out s).edges ∧ Admits out observeFinal t es

/-- States on the two sides have independent types, even across an upgrade
that changes the state representation. -/
def unionView (new : Machine E S) (old : Machine E T) : Sum S T → View E (Sum S T)
  | .inl s => (new.out s).relabel .inl
  | .inr t => (old.out t).relabel .inr

private theorem admits_relabel {U : Type} (v : S → View E S) (w : U → View E U)
    (f : S → U) (hom : ∀ s, w (f s) = (v s).relabel f)
    (b : Bool) (word : List E) (s : S) : Admits w b (f s) word ↔ Admits v b s word := by
  induction word generalizing s with
  | nil => simp only [Admits, hom, View.relabel]
  | cons e es ih =>
    simp only [Admits, hom, View.relabel, List.mem_map]
    constructor
    · rintro ⟨u, ⟨⟨label,t⟩,hm,he⟩,ht⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨t,hm,(ih t).mp ht⟩
    · rintro ⟨t,hm,ht⟩
      exact ⟨f t, ⟨(e,t),hm,rfl⟩, (ih t).mpr ht⟩

structure Certificate (U : Type) where
  generators : List (U × U)
  /-- Each triple derives (x,z) from the already available (x,y) and (y,z). -/
  cuts : List (U × U × U) := []
  deriving Repr

private def known {U : Type} [DecidableEq U] (pairs : List (U × U)) (x y : U) :=
  decide (x = y ∨ (x,y) ∈ pairs)

private def saturate {U : Type} [DecidableEq U] (pairs : List (U × U)) :
    List (U × U × U) → Option (List (U × U))
  | [] => some pairs
  | (x,y,z) :: cs =>
    if known pairs x y && known pairs y z then saturate ((x,z) :: pairs) cs else none

abbrev Closure {U : Type} (g : List (U × U)) := ReflTransGen (fun x y => (x,y) ∈ g)

private theorem known_sound {U : Type} [DecidableEq U] {g pairs : List (U × U)}
    (h : ∀ x y, (x,y) ∈ pairs → Closure g x y) {x y : U} (k : known pairs x y = true) :
    Closure g x y := by
  rcases of_decide_eq_true k with rfl | hm
  · exact .refl _
  · exact h _ _ hm

private theorem saturate_sound {U : Type} [DecidableEq U] {g p q : List (U × U)}
    (cs : List (U × U × U)) (hp : ∀ x y, (x,y) ∈ p → Closure g x y)
    (h : saturate p cs = some q) : ∀ x y, (x,y) ∈ q → Closure g x y := by
  induction cs generalizing p with
  | nil => cases h; exact hp
  | cons cut cs ih =>
    rcases cut with ⟨x,y,z⟩
    simp only [saturate] at h
    split at h <;> rename_i hk
    · obtain ⟨hxy,hyz⟩ := Bool.and_eq_true_iff.mp hk
      apply ih _ h
      intro a b hab
      rcases List.mem_cons.mp hab with he | hm
      · cases he
        exact (known_sound hp hxy).trans (known_sound hp hyz)
      · exact hp _ _ hm
    · contradiction

/-- A relation lifting that takes preorders on states to preorders on
observations. These two laws justify closing generators under identity and cuts. -/
structure PreorderLifting (F : Type → Type) where
  lift {U : Type} : (U → U → Prop) → F U → F U → Prop
  refl {U : Type} {r : U → U → Prop} :
    (∀ x, r x x) → ∀ v, lift r v v
  trans {U : Type} {r : U → U → Prop} :
    (∀ x y z, r x y → r y z → r x z) → ∀ u v w, lift r u v → lift r v w → lift r u w

theorem simulation_up_to_preorder {F : Type → Type} {U : Type} (L : PreorderLifting F)
    (out : U → F U) (g : List (U × U))
    (gen : ∀ x y, (x,y) ∈ g → L.lift (Closure g) (out x) (out y)) :
    ∀ x y, Closure g x y → L.lift (Closure g) (out x) (out y) := by
  intro x y path
  induction path with
  | refl x => exact L.refl ReflTransGen.refl _
  | head edge _ ih => exact L.trans (fun _ _ _ => ReflTransGen.trans) _ _ _ (gen _ _ edge) ih

def viewLifting (E : Type) (b : Bool) : PreorderLifting (View E) where
  lift r x y := (b = true → x.final = true → y.final = true) ∧
    ∀ e t, (e,t) ∈ x.edges → ∃ u, (e,u) ∈ y.edges ∧ r t u
  refl hr _ := ⟨fun _ h => h, fun _ t ht => ⟨t,ht,hr _⟩⟩
  trans hr _ _ _ h₁ h₂ := by
    refine ⟨fun hb ha => h₂.1 hb (h₁.1 hb ha), ?_⟩
    intro e t ht
    obtain ⟨u,hu,htu⟩ := h₁.2 _ _ ht
    obtain ⟨z,hz,huz⟩ := h₂.2 _ _ hu
    exact ⟨z,hz,hr _ _ _ htu huz⟩

def Progress {U : Type} (v : U → View E U) (b : Bool) (r : U → U → Prop) (x y : U) :=
  (viewLifting E b).lift r (v x) (v y)

private def checkUpTo {U : Type} [DecidableEq E] [DecidableEq U] (v : U → View E U)
    (b : Bool) (c : Certificate U) (x y : U) : Bool :=
  match saturate c.generators c.cuts with
  | none => false
  | some pairs =>
    known pairs x y && c.generators.all fun (s,t) =>
      (!b || !(v s).final || (v t).final) &&
      (v s).edges.all fun (e,s') =>
        (v t).edges.any fun (e',t') => decide (e = e') && known pairs s' t'

private theorem checkUpTo_sound {U : Type} [DecidableEq E] [DecidableEq U]
    {v : U → View E U} {b : Bool} {c : Certificate U} {x y : U}
    (h : checkUpTo v b c x y = true) :
    Closure c.generators x y ∧
    ∀ a d, Closure c.generators a d → Progress v b (Closure c.generators) a d := by
  unfold checkUpTo at h
  split at h
  · contradiction
  next pairs hs =>
    have hp := saturate_sound c.cuts (g := c.generators)
      (fun a d had => ReflTransGen.head had (.refl d)) hs
    obtain ⟨base,steps⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨known_sound hp base, ?_⟩
    have gen : ∀ a d, (a,d) ∈ c.generators → Progress v b (Closure c.generators) a d := by
      intro a d had
      obtain ⟨obs,edge⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps (a,d) had)
      refine ⟨fun hb ha => by simpa [hb,ha] using obs, ?_⟩
      intro e t ht
      obtain ⟨⟨e',u⟩,hu,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp edge (e,t) ht)
      obtain ⟨eq,rel⟩ := Bool.and_eq_true_iff.mp ok
      cases of_decide_eq_true eq
      exact ⟨u,hu,known_sound hp rel⟩
    exact simulation_up_to_preorder (viewLifting E b) v c.generators gen

private theorem includes_of_progress {U : Type} {v : U → View E U} {b : Bool}
    {r : U → U → Prop} (progress : ∀ x y, r x y → Progress v b r x y)
    (word : List E) {x y : U} (hxy : r x y) : Admits v b x word → Admits v b y word := by
  induction word generalizing x y with
  | nil => exact fun h hb => (progress _ _ hxy).1 hb (h hb)
  | cons e es ih =>
    rintro ⟨t,ht,tail⟩
    obtain ⟨u,hu,rel⟩ := (progress _ _ hxy).2 _ _ ht
    exact ⟨u,hu,ih rel tail⟩

variable [DecidableEq E] [DecidableEq S] [DecidableEq T]

def checkSimCert (new : Machine E S) (old : Machine E T) (c : Certificate (Sum S T)) :=
  checkUpTo (unionView new old) false c (.inl new.initial) (.inr old.initial)

def checkLangInclusionCert (new : Machine E S) (old : Machine E T) (c : Certificate (Sum S T)) :=
  checkUpTo (unionView new old) true c (.inl new.initial) (.inr old.initial)

private theorem upgrade_inclusion {new : Machine E S} {old : Machine E T}
    {c : Certificate (Sum S T)} {b : Bool}
    (h : checkUpTo (unionView new old) b c (.inl new.initial) (.inr old.initial) = true)
    (word : List E) : Admits new.out b new.initial word → Admits old.out b old.initial word := by
  obtain ⟨rel,prog⟩ := checkUpTo_sound h
  exact fun hw => (admits_relabel _ _ Sum.inr (fun _ => rfl) _ _ _).mp
    (includes_of_progress prog word rel ((admits_relabel _ _ Sum.inl (fun _ => rfl) _ _ _).mpr hw))

/-- A two-carrier simulation at the original machine interfaces. Every
new transition has a same-label old transition continuing in the relation. -/
theorem simCert_implies_simulation {new : Machine E S} {old : Machine E T}
    {c : Certificate (Sum S T)} (h : checkSimCert new old c = true) :
    ∃ r : S → T → Prop, r new.initial old.initial ∧
      ∀ s t, r s t → ∀ e s', (e,s') ∈ (new.out s).edges →
        ∃ t', (e,t') ∈ (old.out t).edges ∧ r s' t' := by
  obtain ⟨initial,step⟩ := checkUpTo_sound h
  refine ⟨fun s t => Closure c.generators (.inl s) (.inr t), initial, ?_⟩
  intro s t rel e s' he
  have hin : (e,Sum.inl s') ∈ (unionView new old (.inl s)).edges :=
    List.mem_map.mpr ⟨(e,s'),he,rfl⟩
  obtain ⟨u,hu,related⟩ := (step _ _ rel).2 _ _ hin
  obtain ⟨⟨e',t'⟩,ht,hmap⟩ := List.mem_map.mp hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hmap
  exact ⟨t',ht,related⟩

theorem simCert_implies_trace_inclusion {new : Machine E S} {old : Machine E T}
    {c : Certificate (Sum S T)} (h : checkSimCert new old c = true) (word : List E) :
    Admits new.out false new.initial word → Admits old.out false old.initial word :=
  upgrade_inclusion h word

theorem langInclusionCert_sound {new : Machine E S} {old : Machine E T}
    {c : Certificate (Sum S T)} (h : checkLangInclusionCert new old c = true) (word : List E) :
    Admits new.out true new.initial word → Admits old.out true old.initial word :=
  upgrade_inclusion h word

def Certificate.symmetric {U : Type} (c : Certificate U) : Certificate U :=
  { c with generators := c.generators ++ c.generators.map Prod.swap }

def checkBisimCert (new : Machine E S) (old : Machine E T) (c : Certificate (Sum S T)) :=
  checkLangInclusionCert new old c.symmetric

theorem bisimCert_sound {new : Machine E S} {old : Machine E T}
    {c : Certificate (Sum S T)} (h : checkBisimCert new old c = true) :
    ∃ r : Sum S T → Sum S T → Prop, r (.inl new.initial) (.inr old.initial) ∧
      (∀ x y, r x y → r y x) ∧ ∀ x y, r x y → Progress (unionView new old) true r x y := by
  obtain ⟨rel,prog⟩ := checkUpTo_sound h
  refine ⟨Closure c.symmetric.generators, rel, ?_, prog⟩
  intro x y path
  induction path with
  | refl x => exact .refl x
  | @head a b _ hab _ ih =>
    apply ih.tail
    rcases List.mem_append.mp hab with hm | hm
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),hm,rfl⟩)
    · obtain ⟨⟨s,t⟩,hsrc,eq⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact List.mem_append_left _ hsrc

/-- The new policy can authorize spend (true) after login (false). Even a
generator for the post-login pair cannot match the newly enabled event. -/
private def wallet (allowSpend : Bool) : Machine Bool Bool :=
  ⟨false, fun logged => ⟨true,
    if logged then (if allowSpend then [(true,true)] else []) else [(false,true)]⟩⟩

theorem falsifier_escalating_upgrade_rejected :
    let c : Certificate (Sum Bool Bool) := ⟨[(.inl false,.inr false),(.inl true,.inr true)],[]⟩
    checkSimCert (wallet false) (wallet false) c = true ∧
    Admits (wallet true).out false false [false,true] ∧
    ¬ Admits (wallet false).out false false [false,true] ∧
    checkSimCert (wallet true) (wallet false) c = false := by
  refine ⟨by decide, ⟨true, by decide, true, by decide, fun h => by cases h⟩, ?_, by decide⟩
  simp [Admits, wallet]

theorem escalating_upgrade_has_no_certificate (c : Certificate (Sum Bool Bool)) :
    checkSimCert (wallet true) (wallet false) c = false := by
  obtain ⟨_,newTrace,denied,_⟩ := falsifier_escalating_upgrade_rejected
  cases h : checkSimCert (wallet true) (wallet false) c with
  | false => rfl
  | true => exact False.elim (denied (simCert_implies_trace_inclusion h _ newTrace))

/-- Equal transition graphs can disagree on an accepting observation. -/
theorem falsifier_new_final_rejected :
    let m := fun final => (⟨(),fun _ => ⟨final,[]⟩⟩ : Machine Unit Unit)
    let c : Certificate (Sum Unit Unit) := ⟨[(.inl (),.inr ())],[]⟩
    checkSimCert (m true) (m false) c = true ∧
    checkLangInclusionCert (m true) (m false) c = false ∧
    checkBisimCert (m true) (m true) c = true := by decide

/-- The successor pair is absent from the generators. One verified cut
through an old state discharges both post-transition obligations. -/
theorem transitivity_cut_accepts :
    let m : Machine Unit Bool := ⟨false,fun _ => ⟨true,[((),true)]⟩⟩
    let g : List (Sum Bool Bool × Sum Bool Bool) :=
      [(.inl false,.inr false),(.inl true,.inr false),(.inr false,.inr true)]
    checkLangInclusionCert m m ⟨g,[]⟩ = false ∧
    checkLangInclusionCert m m ⟨g,[(.inl true,.inr false,.inr true)]⟩ = true := by decide

end Dsig.Coalgebra
