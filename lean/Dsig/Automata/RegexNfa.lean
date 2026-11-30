import Dsig.Automata.AdvancedZoo

/-! # Regular expressions to ε-free automata, compositionally

`GNfa Sym Q` is an ε-free automaton over an arbitrary state type with a complete list of its
states, so "some state" checks stay Boolean. Each regex constructor has an automaton construction
and a language lemma:

* `setNfa p`: `Lang = {[x] | p x}`;
* `epsNfa`, `voidNfa`: `{[]}` and `∅`;
* `altNfa`: union (`altNfa_lang`);
* `catNfa`: concatenation without ε-moves (`catNfa_lang`): the second automaton's first letter
  is read by an edge out of the first's accepting states;

`star` and the conversion to `Dsig.Automata.Nfa (Fin n)` follow. -/
namespace Dsig.Automata.Regex

set_option autoImplicit false

/-! ### Regular expressions -/

inductive Re (Sym : Type) where
  | void
  | eps
  | set (p : Sym → Bool)
  | alt (r s : Re Sym)
  | cat (r s : Re Sym)
  | star (r : Re Sym)

variable {Sym : Type}

inductive Matches : Re Sym → List Sym → Prop where
  | eps : Matches .eps []
  | set {p : Sym → Bool} {x : Sym} : p x = true → Matches (.set p) [x]
  | altL {r s : Re Sym} {w : List Sym} : Matches r w → Matches (.alt r s) w
  | altR {r s : Re Sym} {w : List Sym} : Matches s w → Matches (.alt r s) w
  | cat {r s : Re Sym} {u v : List Sym} : Matches r u → Matches s v → Matches (.cat r s) (u ++ v)
  | starNil {r : Re Sym} : Matches (.star r) []
  | starCons {r : Re Sym} {u v : List Sym} : Matches r u → Matches (.star r) v → Matches (.star r) (u ++ v)

/-! ### Automata over arbitrary state types -/

structure GNfa (Sym Q : Type) where
  states : List Q
  complete : ∀ q, q ∈ states
  init : Q → Bool
  accept : Q → Bool
  edge : Q → Sym → Q → Bool

variable {Q R : Type}

inductive GAcc (A : GNfa Sym Q) : Q → List Sym → Prop where
  | done {q : Q} : A.accept q = true → GAcc A q []
  | step {q r : Q} {x : Sym} {w : List Sym} : A.edge q x r = true → GAcc A r w → GAcc A q (x :: w)

def GNfa.Lang (A : GNfa Sym Q) (w : List Sym) : Prop := ∃ q, A.init q = true ∧ GAcc A q w

/-- Some initial state accepts. -/
def GNfa.hasEps (A : GNfa Sym Q) : Bool := A.states.any fun q => A.init q && A.accept q

/-- Some initial state reads `x` into `r`. -/
def GNfa.startEdge (A : GNfa Sym Q) (x : Sym) (r : Q) : Bool := A.states.any fun q => A.init q && A.edge q x r

theorem hasEps_iff (A : GNfa Sym Q) : A.hasEps = true ↔ A.Lang [] := by
  unfold GNfa.hasEps GNfa.Lang
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
    obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp hq
    exact ⟨q, hi, .done ha⟩
  · rintro ⟨q, hi, hacc⟩
    cases hacc with
    | done ha => exact List.any_eq_true.mpr ⟨q, A.complete q, by simp [hi, ha]⟩

theorem startEdge_iff (A : GNfa Sym Q) (x : Sym) (r : Q) :
    A.startEdge x r = true ↔ ∃ q, A.init q = true ∧ A.edge q x r = true := by
  unfold GNfa.startEdge
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
    exact ⟨q, (Bool.and_eq_true_iff.mp hq).1, (Bool.and_eq_true_iff.mp hq).2⟩
  · rintro ⟨q, hi, he⟩
    exact List.any_eq_true.mpr ⟨q, A.complete q, by simp [hi, he]⟩

/-- A nonempty word is accepted iff its first letter leaves an initial state into a state that
accepts the rest. -/
theorem lang_cons (A : GNfa Sym Q) (x : Sym) (w : List Sym) :
    A.Lang (x :: w) ↔ ∃ r, A.startEdge x r = true ∧ GAcc A r w := by
  constructor
  · rintro ⟨q, hi, hacc⟩
    cases hacc with
    | step he hw => exact ⟨_, (startEdge_iff A x _).mpr ⟨q, hi, he⟩, hw⟩
  · rintro ⟨r, hs, hw⟩
    obtain ⟨q, hi, he⟩ := (startEdge_iff A x r).mp hs
    exact ⟨q, hi, .step he hw⟩

/-! ### Letters, ε and ∅ -/

def setNfa (p : Sym → Bool) : GNfa Sym Bool :=
  { states := [false, true], complete := fun q => by cases q <;> simp
    init := fun q => !q, accept := fun q => q, edge := fun q x r => !q && r && p x }

theorem setNfa_lang (p : Sym → Bool) (w : List Sym) : (setNfa p).Lang w ↔ ∃ x, w = [x] ∧ p x = true := by
  constructor
  · rintro ⟨q, hi, hacc⟩
    cases q with
    | true => simp [setNfa] at hi
    | false =>
      cases hacc with
      | done ha => simp [setNfa] at ha
      | @step _ r x w he hw =>
        cases r with
        | false => simp [setNfa] at he
        | true =>
          cases hw with
          | done _ => exact ⟨x, rfl, by simpa [setNfa] using he⟩
          | @step _ r' y w' he' _ => simp [setNfa] at he'
  · rintro ⟨x, rfl, hx⟩
    exact ⟨false, rfl, .step (q := false) (r := true) (by simp [setNfa, hx]) (.done rfl)⟩

def epsNfa : GNfa Sym Unit :=
  { states := [()], complete := fun _ => List.mem_singleton.mpr rfl
    init := fun _ => true, accept := fun _ => true, edge := fun _ _ _ => false }

theorem epsNfa_lang (w : List Sym) : (epsNfa (Sym := Sym)).Lang w ↔ w = [] := by
  constructor
  · rintro ⟨_, _, hacc⟩
    cases hacc with
    | done _ => rfl
    | step he _ => cases he
  · rintro rfl; exact ⟨(), rfl, .done rfl⟩

def voidNfa : GNfa Sym Unit :=
  { states := [()], complete := fun _ => List.mem_singleton.mpr rfl
    init := fun _ => true, accept := fun _ => false, edge := fun _ _ _ => false }

theorem voidNfa_lang (w : List Sym) : ¬ (voidNfa (Sym := Sym)).Lang w := by
  rintro ⟨_, _, hacc⟩
  cases hacc with
  | done ha => cases ha
  | step he _ => cases he

/-! ### Union -/

def altNfa (A : GNfa Sym Q) (B : GNfa Sym R) : GNfa Sym (Q ⊕ R) :=
  { states := A.states.map Sum.inl ++ B.states.map Sum.inr
    complete := fun q => by
      cases q with
      | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)
      | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, B.complete b, rfl⟩)
    init := fun q => Sum.elim A.init B.init q
    accept := fun q => Sum.elim A.accept B.accept q
    edge := fun q x r => match q, r with
      | .inl a, .inl a' => A.edge a x a'
      | .inr b, .inr b' => B.edge b x b'
      | _, _ => false }

theorem altNfa_inl {A : GNfa Sym Q} {B : GNfa Sym R} {a : Q} {w : List Sym} :
    GAcc (altNfa A B) (.inl a) w ↔ GAcc A a w := by
  constructor
  · intro h
    generalize hq : (Sum.inl a : Q ⊕ R) = q at h
    induction h generalizing a with
    | done ha => subst hq; exact .done ha
    | @step q r x w he _ ih =>
      subst hq
      cases r with
      | inl a' => exact .step he (ih rfl)
      | inr _ => cases he
  · intro h
    induction h with
    | done ha => exact .done ha
    | @step q r x _ he _ ih => exact .step (show (altNfa A B).edge (.inl q) x (.inl r) = true from he) ih

theorem altNfa_inr {A : GNfa Sym Q} {B : GNfa Sym R} {b : R} {w : List Sym} :
    GAcc (altNfa A B) (.inr b) w ↔ GAcc B b w := by
  constructor
  · intro h
    generalize hq : (Sum.inr b : Q ⊕ R) = q at h
    induction h generalizing b with
    | done ha => subst hq; exact .done ha
    | @step q r x w he _ ih =>
      subst hq
      cases r with
      | inl _ => cases he
      | inr b' => exact .step he (ih rfl)
  · intro h
    induction h with
    | done ha => exact .done ha
    | @step q r x _ he _ ih => exact .step (show (altNfa A B).edge (.inr q) x (.inr r) = true from he) ih

theorem altNfa_lang (A : GNfa Sym Q) (B : GNfa Sym R) (w : List Sym) :
    (altNfa A B).Lang w ↔ A.Lang w ∨ B.Lang w := by
  constructor
  · rintro ⟨q, hi, hacc⟩
    cases q with
    | inl a => exact .inl ⟨a, hi, altNfa_inl.mp hacc⟩
    | inr b => exact .inr ⟨b, hi, altNfa_inr.mp hacc⟩
  · rintro (⟨a, hi, h⟩ | ⟨b, hi, h⟩)
    · exact ⟨.inl a, hi, altNfa_inl.mpr h⟩
    · exact ⟨.inr b, hi, altNfa_inr.mpr h⟩

/-! ### Concatenation -/

def catNfa (A : GNfa Sym Q) (B : GNfa Sym R) : GNfa Sym (Q ⊕ R) :=
  { states := A.states.map Sum.inl ++ B.states.map Sum.inr
    complete := (altNfa A B).complete
    init := fun q => match q with
      | .inl a => A.init a
      | .inr b => B.init b && A.hasEps
    accept := fun q => match q with
      | .inl a => A.accept a && B.hasEps
      | .inr b => B.accept b
    edge := fun q x r => match q, r with
      | .inl a, .inl a' => A.edge a x a'
      | .inl a, .inr b' => A.accept a && B.startEdge x b'
      | .inr b, .inr b' => B.edge b x b'
      | .inr _, .inl _ => false }

theorem catNfa_inr {A : GNfa Sym Q} {B : GNfa Sym R} {b : R} {w : List Sym} :
    GAcc (catNfa A B) (.inr b) w ↔ GAcc B b w := by
  constructor
  · intro h
    generalize hq : (Sum.inr b : Q ⊕ R) = q at h
    induction h generalizing b with
    | done ha => subst hq; exact .done ha
    | @step q r x w he _ ih =>
      subst hq
      cases r with
      | inl _ => cases he
      | inr b' => exact .step he (ih rfl)
  · intro h
    induction h with
    | done ha => exact .done ha
    | @step q r x _ he _ ih => exact .step (show (catNfa A B).edge (.inr q) x (.inr r) = true from he) ih

/-- From a first-automaton state: a word read there splits into a part the first automaton
accepts from that state and a part the second accepts. -/
theorem catNfa_inl {A : GNfa Sym Q} {B : GNfa Sym R} {a : Q} {w : List Sym} :
    GAcc (catNfa A B) (.inl a) w ↔ ∃ u v, w = u ++ v ∧ GAcc A a u ∧ B.Lang v := by
  constructor
  · intro h
    generalize hq : (Sum.inl a : Q ⊕ R) = q at h
    induction h generalizing a with
    | done ha =>
      subst hq
      obtain ⟨haa, hb⟩ := Bool.and_eq_true_iff.mp ha
      exact ⟨[], [], rfl, .done haa, (hasEps_iff B).mp hb⟩
    | @step q r x w he hw ih =>
      subst hq
      cases r with
      | inl a' =>
        obtain ⟨u, v, rfl, hu, hv⟩ := ih rfl
        exact ⟨x :: u, v, rfl, .step he hu, hv⟩
      | inr b' =>
        obtain ⟨haa, hs⟩ := Bool.and_eq_true_iff.mp he
        exact ⟨[], x :: w, rfl, .done haa, (lang_cons B x w).mpr ⟨b', hs, catNfa_inr.mp hw⟩⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    induction hu with
    | @done q ha =>
      cases v with
      | nil => exact .done (by show A.accept q && B.hasEps = true; rw [ha, (hasEps_iff B).mpr hv]; rfl)
      | cons y v =>
        obtain ⟨b', hs, hb⟩ := (lang_cons B y v).mp hv
        exact .step (r := .inr b') (by show A.accept q && B.startEdge y b' = true; rw [ha, hs]; rfl)
          (catNfa_inr.mpr hb)
    | @step q r x _ he _ ih => exact .step (show (catNfa A B).edge (.inl q) x (.inl r) = true from he) ih

theorem catNfa_lang (A : GNfa Sym Q) (B : GNfa Sym R) (w : List Sym) :
    (catNfa A B).Lang w ↔ ∃ u v, w = u ++ v ∧ A.Lang u ∧ B.Lang v := by
  constructor
  · rintro ⟨q, hi, hacc⟩
    cases q with
    | inl a =>
      obtain ⟨u, v, rfl, hu, hv⟩ := catNfa_inl.mp hacc
      exact ⟨u, v, rfl, ⟨a, hi, hu⟩, hv⟩
    | inr b =>
      obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp hi
      exact ⟨[], w, rfl, (hasEps_iff A).mp he, ⟨b, hb, catNfa_inr.mp hacc⟩⟩
  · rintro ⟨u, v, rfl, ⟨a, hi, hu⟩, hv⟩
    cases u with
    | nil =>
      obtain ⟨b, hb, hbv⟩ := hv
      exact ⟨.inr b, by show B.init b && A.hasEps = true; rw [hb, (hasEps_iff A).mpr ⟨a, hi, hu⟩]; rfl,
        catNfa_inr.mpr hbv⟩
    | cons x u => exact ⟨.inl a, hi, catNfa_inl.mpr ⟨x :: u, v, rfl, hu, hv⟩⟩

/-! ### Star -/

/-- Words that split into nonempty words of `A`'s language. -/
inductive StarLang (A : GNfa Sym Q) : List Sym → Prop where
  | nil : StarLang A []
  | cons {u v : List Sym} : u ≠ [] → A.Lang u → StarLang A v → StarLang A (u ++ v)

def starNfa (A : GNfa Sym Q) : GNfa Sym (Option Q) :=
  { states := none :: A.states.map some
    complete := fun q => by
      cases q with
      | none => exact List.mem_cons_self
      | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)
    init := fun q => q.isNone
    accept := fun q => match q with
      | none => true
      | some a => A.accept a
    edge := fun q x r => match q, r with
      | none, some a' => A.startEdge x a'
      | some a, some a' => A.edge a x a' || (A.accept a && A.startEdge x a')
      | _, none => false }

/-- From a state of `A`: the rest of the current piece, then more pieces. -/
theorem starNfa_some_mp {A : GNfa Sym Q} {a : Q} {w : List Sym} (h : GAcc (starNfa A) (some a) w) :
    ∃ u v, w = u ++ v ∧ GAcc A a u ∧ StarLang A v := by
  generalize hq : (some a : Option Q) = q at h
  induction h generalizing a with
  | done ha => subst hq; exact ⟨[], [], rfl, .done ha, .nil⟩
  | @step q r x w he hw ih =>
    subst hq
    cases r with
    | none => cases he
    | some a' =>
      obtain ⟨u, v, rfl, hu, hv⟩ := ih rfl
      rcases Bool.or_eq_true_iff.mp he with he | he
      · exact ⟨x :: u, v, rfl, .step he hu, hv⟩
      · obtain ⟨haa, hs⟩ := Bool.and_eq_true_iff.mp he
        refine ⟨[], (x :: u) ++ v, rfl, .done haa, .cons (List.cons_ne_nil _ _) ?_ hv⟩
        exact (lang_cons A x u).mpr ⟨a', hs, hu⟩

theorem starNfa_some_mpr {A : GNfa Sym Q} {v : List Sym} (hv : StarLang A v) :
    ∀ {a : Q} {u : List Sym}, GAcc A a u → GAcc (starNfa A) (some a) (u ++ v) := by
  induction hv with
  | nil =>
    intro a u hu
    rw [List.append_nil]
    induction hu with
    | done ha => exact .done ha
    | @step q r x w he _ ih =>
      exact .step (show (starNfa A).edge (some q) x (some r) = true by
        show (A.edge q x r || _) = true; rw [he]; rfl) ih
  | @cons u1 v1 hne hu1 _ ihv =>
    intro a u hu
    induction hu with
    | @done q ha =>
      cases u1 with
      | nil => exact absurd rfl hne
      | cons y u1' =>
        obtain ⟨a1, hs, hb⟩ := (lang_cons A y u1').mp hu1
        exact .step (show (starNfa A).edge (some q) y (some a1) = true by
          show (A.edge q y a1 || (A.accept q && A.startEdge y a1)) = true; rw [ha, hs]; simp) (ihv hb)
    | @step q r x w he _ ih =>
      exact .step (show (starNfa A).edge (some q) x (some r) = true by
        show (A.edge q x r || _) = true; rw [he]; rfl) ih

theorem starNfa_lang (A : GNfa Sym Q) (w : List Sym) : (starNfa A).Lang w ↔ StarLang A w := by
  constructor
  · rintro ⟨q, hi, hacc⟩
    cases q with
    | some _ => cases hi
    | none =>
      cases hacc with
      | done _ => exact .nil
      | @step _ r x w he hw =>
        cases r with
        | none => cases he
        | some a' =>
          obtain ⟨u, v, rfl, hu, hv⟩ := starNfa_some_mp hw
          exact .cons (u := x :: u) (List.cons_ne_nil _ _) ((lang_cons A x u).mpr ⟨a', he, hu⟩) hv
  · intro h
    cases h with
    | nil => exact ⟨none, rfl, .done rfl⟩
    | @cons u v hne hu hv =>
      cases u with
      | nil => exact absurd rfl hne
      | cons y u' =>
        obtain ⟨a1, hs, hb⟩ := (lang_cons A y u').mp hu
        exact ⟨none, rfl, .step (show (starNfa A).edge none y (some a1) = true from hs)
          (starNfa_some_mpr hv hb)⟩

/-! ### Compiling a regex -/

def compile : Re Sym → (Q : Type) × GNfa Sym Q
  | .void => ⟨Unit, voidNfa⟩
  | .eps => ⟨Unit, epsNfa⟩
  | .set p => ⟨Bool, setNfa p⟩
  | .alt r s => ⟨_, altNfa (compile r).2 (compile s).2⟩
  | .cat r s => ⟨_, catNfa (compile r).2 (compile s).2⟩
  | .star r => ⟨_, starNfa (compile r).2⟩

theorem matches_cat_iff {r s : Re Sym} {w : List Sym} :
    Matches (.cat r s) w ↔ ∃ u v, w = u ++ v ∧ Matches r u ∧ Matches s v := by
  constructor
  · intro h; cases h with | cat hu hv => exact ⟨_, _, rfl, hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩; exact .cat hu hv

theorem matches_star_iff {r : Re Sym} {A : GNfa Sym Q} (hA : ∀ u, A.Lang u ↔ Matches r u) {w : List Sym} :
    StarLang A w ↔ Matches (.star r) w := by
  constructor
  · intro h
    induction h with
    | nil => exact .starNil
    | cons _ hu _ ih => exact .starCons ((hA _).mp hu) ih
  · intro h
    generalize hr : Re.star r = rr at h
    induction h with
    | starNil => exact .nil
    | @starCons r' u v hu _ _ ihv =>
      cases hr
      by_cases hne : u = []
      · subst hne; exact ihv rfl
      · exact .cons hne ((hA u).mpr hu) (ihv rfl)
    | _ => cases hr

/-- **The compiled automaton accepts exactly the words the regex matches.** -/
theorem compile_lang : ∀ (r : Re Sym) (w : List Sym), (compile r).2.Lang w ↔ Matches r w
  | .void, w => ⟨fun h => absurd h (voidNfa_lang w), fun h => by cases h⟩
  | .eps, w => by
    show epsNfa.Lang w ↔ _
    rw [epsNfa_lang]
    constructor
    · rintro rfl; exact .eps
    · intro h; cases h; rfl
  | .set p, w => by
    show (setNfa p).Lang w ↔ _
    rw [setNfa_lang]
    constructor
    · rintro ⟨x, rfl, hx⟩; exact .set hx
    · intro h; cases h with | set hx => exact ⟨_, rfl, hx⟩
  | .alt r s, w => by
    show (altNfa (compile r).2 (compile s).2).Lang w ↔ _
    rw [altNfa_lang, compile_lang r, compile_lang s]
    constructor
    · rintro (h | h)
      · exact .altL h
      · exact .altR h
    · intro h; cases h with
      | altL h => exact .inl h
      | altR h => exact .inr h
  | .cat r s, w => by
    show (catNfa (compile r).2 (compile s).2).Lang w ↔ _
    rw [catNfa_lang, matches_cat_iff]
    simp only [compile_lang r, compile_lang s]
  | .star r, w => by
    show (starNfa (compile r).2).Lang w ↔ _
    rw [starNfa_lang]
    exact matches_star_iff (compile_lang r)

/-! ### To a `Fin n` automaton -/

def toNfa (A : GNfa Sym Q) : Nfa Sym A.states.length where
  init i := A.init A.states[i]
  accept i := A.accept A.states[i]
  edge i x j := A.edge A.states[i] x A.states[j]

theorem toNfa_acc (A : GNfa Sym Q) {i : Fin A.states.length} {w : List Sym} :
    AcceptsFrom (toNfa A) i w ↔ GAcc A A.states[i] w := by
  constructor
  · intro h
    induction h with
    | done ha => exact .done ha
    | step he _ ih => exact .step he ih
  · intro h
    generalize hq : A.states[i] = q at h
    induction h generalizing i with
    | done ha => subst hq; exact .done ha
    | @step q r x w he _ ih =>
      obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp (A.complete r)
      subst hq
      exact .step (r := ⟨j, hj⟩) (show A.edge A.states[i] x A.states[j] = true by rw [hjr]; exact he) (ih hjr)

theorem toNfa_lang (A : GNfa Sym Q) (w : List Sym) : (toNfa A).Lang w ↔ A.Lang w := by
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨_, hi, (toNfa_acc A).mp h⟩
  · rintro ⟨q, hi, h⟩
    obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp (A.complete q)
    exact ⟨⟨j, hj⟩, by show A.init A.states[j] = true; rw [hjq]; exact hi,
      (toNfa_acc A).mpr (by rw [show A.states[(⟨j, hj⟩ : Fin _)] = q from hjq]; exact h)⟩

/-! ### Search: some infix matches -/

def anyStar : Re Sym := .star (.set fun _ => true)

theorem matches_anyStar (w : List Sym) : Matches (anyStar (Sym := Sym)) w := by
  induction w with
  | nil => exact .starNil
  | cons x w ih => exact .starCons (u := [x]) (.set rfl) ih

/-- `Σ* r Σ*`. -/
def search (r : Re Sym) : Re Sym := .cat anyStar (.cat r anyStar)

theorem matches_search {r : Re Sym} {w : List Sym} :
    Matches (search r) w ↔ ∃ u v z, w = u ++ v ++ z ∧ Matches r v := by
  unfold search
  rw [matches_cat_iff]
  constructor
  · rintro ⟨u, vz, rfl, _, h⟩
    obtain ⟨v, z, rfl, hv, _⟩ := matches_cat_iff.mp h
    exact ⟨u, v, z, by rw [List.append_assoc], hv⟩
  · rintro ⟨u, v, z, rfl, hv⟩
    exact ⟨u, v ++ z, by rw [List.append_assoc], matches_anyStar u,
      matches_cat_iff.mpr ⟨v, z, rfl, hv, matches_anyStar z⟩⟩

/-- The `Fin n` automaton of "some infix matches `r`". -/
def searchNfa (r : Re Sym) := toNfa (compile (search r)).2

theorem searchNfa_lang (r : Re Sym) (w : List Sym) :
    (searchNfa r).Lang w ↔ ∃ u v z, w = u ++ v ++ z ∧ Matches r v := by
  unfold searchNfa
  rw [toNfa_lang, compile_lang, matches_search]

/-! ### Changing the alphabet -/

/-- Relabel a regex's letter sets. -/
def Re.mapSets {Sym' : Type} (g : (Sym → Bool) → (Sym' → Bool)) : Re Sym → Re Sym'
  | .void => .void
  | .eps => .eps
  | .set p => .set (g p)
  | .alt r s => .alt (r.mapSets g) (s.mapSets g)
  | .cat r s => .cat (r.mapSets g) (s.mapSets g)
  | .star r => .star (r.mapSets g)

/-- Every letter set of `r` is read the same through `f` and `g`. -/
def Re.Respects {Sym' : Type} (f : Sym → Sym') (g : (Sym → Bool) → (Sym' → Bool)) : Re Sym → Prop
  | .void | .eps => True
  | .set p => ∀ x, g p (f x) = p x
  | .alt r s | .cat r s => r.Respects f g ∧ s.Respects f g
  | .star r => r.Respects f g

/-- If the relabelling respects every letter set, a word matches iff its image does. -/
theorem matches_map {Sym' : Type} {f : Sym → Sym'} {g : (Sym → Bool) → (Sym' → Bool)} :
    ∀ (r : Re Sym), r.Respects f g → ∀ (w : List Sym), Matches (r.mapSets g) (w.map f) ↔ Matches r w
  | .void, _, w => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .eps, _, w => by
    constructor
    · intro h
      generalize hw : w.map f = w' at h
      cases h
      rw [List.map_eq_nil_iff.mp hw]; exact .eps
    · intro h; cases h; exact .eps
  | .set p, hp, w => by
    constructor
    · intro h
      generalize hw : w.map f = w' at h
      cases h with
      | @set _ x hx =>
        obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hw
        exact .set (by rw [← hp y]; exact hx)
    · intro h; cases h with | set hx => exact .set (by rw [hp]; exact hx)
  | .alt r s, ⟨hr, hs⟩, w => by
    constructor
    · intro h; cases h with
      | altL h => exact .altL ((matches_map r hr w).mp h)
      | altR h => exact .altR ((matches_map s hs w).mp h)
    · intro h; cases h with
      | altL h => exact .altL ((matches_map r hr w).mpr h)
      | altR h => exact .altR ((matches_map s hs w).mpr h)
  | .cat r s, ⟨hr, hs⟩, w => by
    show Matches (.cat _ _) _ ↔ _
    rw [matches_cat_iff, matches_cat_iff]
    constructor
    · rintro ⟨u', v', huv, hu, hv⟩
      obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp huv
      exact ⟨u, v, rfl, (matches_map r hr u).mp hu, (matches_map s hs v).mp hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u.map f, v.map f, List.map_append .., (matches_map r hr u).mpr hu, (matches_map s hs v).mpr hv⟩
  | .star r, hr, w => by
    have key : ∀ w', Matches (.star (r.mapSets g)) w' → ∀ w, w' = w.map f → Matches (.star r) w := by
      intro w' h
      generalize hrr : Re.star (r.mapSets g) = rr at h
      induction h with
      | starNil => intro w hw; cases w with | nil => exact .starNil | cons _ _ => simp at hw
      | @starCons r' u' v' hu _ _ ihv =>
        cases hrr
        intro w hw
        obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hw.symm
        exact .starCons ((matches_map r hr u).mp hu) (ihv rfl v rfl)
      | _ => cases hrr
    constructor
    · intro h; exact key _ h w rfl
    · intro h
      generalize hrr : Re.star r = rr at h
      induction h with
      | starNil => cases hrr; exact .starNil
      | @starCons r' u v hu _ _ ihv =>
        cases hrr
        rw [List.map_append]
        exact .starCons ((matches_map r hr u).mpr hu) (ihv rfl)
      | _ => cases hrr

end Dsig.Automata.Regex
