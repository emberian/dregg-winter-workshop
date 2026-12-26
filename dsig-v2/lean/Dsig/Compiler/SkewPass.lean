-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabLinElim
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Passes whose cuts do not line up, and arms run before their branch

Two things a compiler does that a proof by synchronized steps cannot follow.

**Skew.** A pass `U` from `A` to `M` and a pass `L` from `M` to `C` each have their own places where a run may be
entered or left (`Skew.enter`, `Skew.leave`). The places need not be the same in `M`: a value `U` has written may
still be a sum that `L` has not. `Skew.comp` composes them. A state of the composite has a state of each and a
common future in `M` with a transition to it from either side; it is entered where `U`'s side runs ahead to `L`'s
(`flush`) and left where `L`'s runs ahead to `U`'s (`drain`). `companion_conjoint`: a run from an entrance to an exit
is a pair of runs with `(flush ≫ l) ≫ drain = u` in `M`. `observable_comp` and `realizable_comp`: if from every
entrance (exit) each pass can be driven on to an exit (an entrance), so can the composite. The construction is
that of `Towers.Skew.Composition` (github.com/fare/towers, in Cubical Agda), here with plain equality of runs.

**Witnesses.** For circuits a pass is a `Split`: a witness of the target gives one of the source and back. Between two
passes whose intermediate relations are cut at different places stands a third `Split`, the realignment
(`Split.skew`). `elimSplit` is linear elimination with compaction as one.

**Arms before their branch.** `spec` runs both arms of a branch and joins them on the cells they may have changed. It is
the branch when neither arm can fail (`spec_eq`), and whatever it gives, the branch gives (`spec_sound`); but it exists only if
the arm not taken runs as well (`spec_isSome`), so an arm with a trap, a check or a bounded lookup loses honest runs
(`trap_refuted`). A load may be made before a store exactly when no store aliases it (`load_before_store`,
`alias_refuted`). `RvLift.Arx.liftFork` is this for a RISC-V branch over programs of words, where the failures are
condition registers, port accesses and output, and `RvLift.Arx.liftFork_lifts` its proof; `WRegionSlab.lowerN` runs both arms
of a `gamma` this way, unmasked where they are pure.
-/

namespace Dsig.Compiler.SkewPass

set_option autoImplicit false

/-! ## Computations and skew passes -/

/-- States and the runs between them. -/
structure Comp where
  Ob : Type
  Hom : Ob → Ob → Type
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d), comp (comp f g) h = comp f (comp g h)

/-- An implementation of `A` in `C`: runs that are runs of both (`abs`, `con`), the states where a run on `C` may be
entered and those where it may be left. -/
structure Skew (A C : Comp) where
  Ob : Type
  Hom : Ob → Ob → Type
  absOb : Ob → A.Ob
  conOb : Ob → C.Ob
  abs : ∀ {x y}, Hom x y → A.Hom (absOb x) (absOb y)
  con : ∀ {x y}, Hom x y → C.Hom (conOb x) (conOb y)
  Enter : Type
  Leave : Type
  enter : Enter → Ob
  leave : Leave → Ob

/-- From every entrance, however far `C` has run, it can run on to an exit, and the whole is a run of both. -/
def Observable {A C : Comp} (P : Skew A C) : Prop :=
  ∀ (e : P.Enter) {z : C.Ob} (f : C.Hom (P.conOb (P.enter e)) z),
    ∃ (l : P.Leave) (g : P.Hom (P.enter e) (P.leave l)) (k : C.Hom z (P.conOb (P.leave l))), P.con g = C.comp f k

/-- From every exit, however far `A` has run, it can run on to an entrance, and the whole is a run of both. -/
def Realizable {A C : Comp} (P : Skew A C) : Prop :=
  ∀ (l : P.Leave) {z : A.Ob} (f : A.Hom (P.absOb (P.leave l)) z),
    ∃ (e : P.Enter) (g : P.Hom (P.leave l) (P.enter e)) (k : A.Hom z (P.absOb (P.enter e))), P.abs g = A.comp f k

section
variable {A M C : Comp} (U : Skew A M) (L : Skew M C)

/-- A state of each pass, and what `M` has still to do from either to be at one state. -/
structure Joined where
  u : U.Ob
  l : L.Ob
  future : M.Ob
  fromU : M.Hom (U.conOb u) future
  fromL : M.Hom (L.absOb l) future

/-- A run of each pass and of the common future, the two ways round equal on both sides. -/
structure JoinedHom (x y : Joined U L) where
  u : U.Hom x.u y.u
  l : L.Hom x.l y.l
  future : M.Hom x.future y.future
  sideU : M.comp x.fromU future = M.comp (U.con u) y.fromU
  sideL : M.comp x.fromL future = M.comp (L.abs l) y.fromL

/-- `U`'s side has yet to run `f` to be where `L`'s is. -/
def flushed {u : U.Ob} {l : L.Ob} (f : M.Hom (U.conOb u) (L.absOb l)) : Joined U L := ⟨u, l, _, f, M.id _⟩

/-- `L`'s side has yet to run `d` to be where `U`'s is. -/
def drained {u : U.Ob} {l : L.Ob} (d : M.Hom (L.absOb l) (U.conOb u)) : Joined U L := ⟨u, l, _, M.id _, d⟩

/-- **The composite**, entered over a flush and left over a drain. -/
def Skew.comp : Skew A C where
  Ob := Joined U L
  Hom := JoinedHom U L
  absOb x := U.absOb x.u
  conOb x := L.conOb x.l
  abs f := U.abs f.u
  con f := L.con f.l
  Enter := Σ (u : U.Enter) (l : L.Enter), M.Hom (U.conOb (U.enter u)) (L.absOb (L.enter l))
  Leave := Σ (u : U.Leave) (l : L.Leave), M.Hom (L.absOb (L.leave l)) (U.conOb (U.leave u))
  enter e := flushed U L e.2.2
  leave e := drained U L e.2.2

variable {U L}

/-- **From a flush to a drain**: a run of the composite is a run of each pass with `(flush ≫ l) ≫ drain = u`. -/
def ofRoundTrip {u u' : U.Ob} {l l' : L.Ob} (f : M.Hom (U.conOb u) (L.absOb l)) (d : M.Hom (L.absOb l') (U.conOb u'))
    (uu : U.Hom u u') (ll : L.Hom l l') (h : M.comp (M.comp f (L.abs ll)) d = U.con uu) :
    JoinedHom U L (flushed U L f) (drained U L d) :=
  ⟨uu, ll, M.comp (L.abs ll) d, by
    show M.comp f (M.comp (L.abs ll) d) = M.comp (U.con uu) (M.id _)
    rw [← M.assoc, h, M.comp_id], by
    show M.comp (M.id _) (M.comp (L.abs ll) d) = M.comp (L.abs ll) d
    rw [M.id_comp]⟩

theorem companion_conjoint {u u' : U.Ob} {l l' : L.Ob} (f : M.Hom (U.conOb u) (L.absOb l)) (d : M.Hom (L.absOb l') (U.conOb u'))
    (uu : U.Hom u u') (ll : L.Hom l l') :
    (∃ g : JoinedHom U L (flushed U L f) (drained U L d), g.u = uu ∧ g.l = ll) ↔ M.comp (M.comp f (L.abs ll)) d = U.con uu := by
  constructor
  · rintro ⟨g, rfl, rfl⟩
    have h1 : M.comp f g.future = M.comp (U.con g.u) (M.id _) := g.sideU
    have h2 : M.comp (M.id _) g.future = M.comp (L.abs g.l) d := g.sideL
    rw [M.id_comp] at h2
    rw [M.comp_id, h2] at h1
    exact (M.assoc f (L.abs g.l) d).trans h1
  · exact fun h => ⟨ofRoundTrip f d uu ll h, rfl, rfl⟩

/-- From a drain to a flush, the passes change places. -/
def ofReturnTrip {u u' : U.Ob} {l l' : L.Ob} (d : M.Hom (L.absOb l) (U.conOb u)) (f : M.Hom (U.conOb u') (L.absOb l'))
    (uu : U.Hom u u') (ll : L.Hom l l') (h : M.comp (M.comp d (U.con uu)) f = L.abs ll) :
    JoinedHom U L (drained U L d) (flushed U L f) :=
  ⟨uu, ll, M.comp (U.con uu) f, by
    show M.comp (M.id _) (M.comp (U.con uu) f) = M.comp (U.con uu) f
    rw [M.id_comp], by
    show M.comp d (M.comp (U.con uu) f) = M.comp (L.abs ll) (M.id _)
    rw [← M.assoc, h, M.comp_id]⟩

/-- **Two passes that can be left can be left as one**, wherever in `M` each is left. -/
theorem observable_comp (hU : Observable U) (hL : Observable L) : Observable (Skew.comp U L) := by
  rintro ⟨eu, el, fl⟩ z f
  obtain ⟨ll, g, k, hk⟩ := hL el f
  obtain ⟨lu, h, d, hd⟩ := hU eu (M.comp fl (L.abs g))
  exact ⟨⟨lu, ll, d⟩, ofRoundTrip fl d h g hd.symm, k, hk⟩

/-- **Two passes that can be entered can be entered as one.** -/
theorem realizable_comp (hU : Realizable U) (hL : Realizable L) : Realizable (Skew.comp U L) := by
  rintro ⟨lu, ll, dr⟩ z f
  obtain ⟨eu, g, k, hk⟩ := hU lu f
  obtain ⟨el, h, fl, hf⟩ := hL ll (M.comp dr (U.con g))
  exact ⟨⟨eu, el, fl⟩, ofReturnTrip dr fl g h hf.symm, k, hk⟩

end

/-! ## Witnesses -/

/-- A pass between two relations on a statement `x`, with the map of witnesses either way. -/
structure Split {X W V : Type} (R : X → W → Prop) (S : X → V → Prop) where
  extract : X → V → W
  lift : X → W → V
  sound : ∀ x v, S x v → R x (extract x v)
  complete : ∀ x w, R x w → S x (lift x w)

section
variable {X W V V' Y : Type} {R : X → W → Prop} {S : X → V → Prop} {S' : X → V' → Prop} {T : X → Y → Prop}

def Split.comp (p : Split R S) (q : Split S T) : Split R T where
  extract x v := p.extract x (q.extract x v)
  lift x w := q.lift x (p.lift x w)
  sound x v h := p.sound x _ (q.sound x v h)
  complete x w h := q.complete x _ (p.complete x w h)

/-- **Two passes cut at different places**: `slack` takes a witness at the cut where `p` leaves off to one at the
cut where `q` takes over, and back. -/
def Split.skew (p : Split R S) (slack : Split S S') (q : Split S' T) : Split R T := (p.comp slack).comp q

theorem Split.iff (p : Split R S) (x : X) : (∃ v, S x v) ↔ ∃ w, R x w :=
  ⟨fun ⟨v, h⟩ => ⟨_, p.sound x v h⟩, fun ⟨w, h⟩ => ⟨_, p.complete x w h⟩⟩
end

/-- Linear elimination with compaction: a word that is a form of others is not committed; it is put back from them. -/
def elimSplit {keep : List Nat} {c c' : SlabCall.Circuit} {kept : Array Nat}
    (h : SlabLinElim.elimCompact keep c = some (c', kept)) :
    Split (fun pub w => c.Sat pub w) (fun pub w => c'.Sat pub w) where
  extract _ w := SlabLinElim.elimCompactView keep c w
  lift _ w k := w (kept.getD k 0)
  sound pub w hs := SlabLinElim.elimCompact_sound h pub w hs
  complete pub w hs := SlabLinElim.elimCompact_complete h pub w hs

/-! ## A pass of witnesses as a skew pass

For each public statement we can submit satisfying witnesses in batches. States record
the witnesses already delivered in order. Runs record *how they were batched*. Thus two
runs between the same endpoints may differ, and no run can rewind or rewrite a delivery.
At an entrance the pass has just lifted a source submission. At an exit it has just
extracted a target submission. We keep the original of each submission, since elimination
can discard unused words and extracting after lifting need not return the same function.
-/

/-- The ordered batches sent between two histories. -/
def Delivery {A : Type} (old new : List A) := {bs : List (List A) // old ++ bs.flatten = new}

def deliveries (A : Type) : Comp where
  Ob := List A
  Hom := Delivery
  id _ := ⟨[], List.append_nil _⟩
  comp f g := ⟨f.val ++ g.val, by rw [List.flatten_append, ← List.append_assoc, f.property, g.property]⟩
  id_comp _ := Subtype.ext (List.nil_append _)
  comp_id _ := Subtype.ext (List.append_nil _)
  assoc _ _ _ := Subtype.ext (List.append_assoc ..)

abbrev witnesses {X W : Type} (R : X → W → Prop) (x : X) : Comp :=
  deliveries {w // R x w}

namespace Delivery

variable {A B : Type}

/-- Past submissions retain their side of origin. The latest one is still available in batches. -/
abbrev Entry (A B : Type) := List (A ⊕ B) × List (List A)
abbrev Exit (A B : Type) := List (A ⊕ B) × List (List B)
abbrev State (A B : Type) := Entry A B ⊕ Exit A B

def history : State A B → List (A ⊕ B)
  | .inl (past, bs) => past ++ bs.flatten.map Sum.inl
  | .inr (past, bs) => past ++ bs.flatten.map Sum.inr

/-- A handover archives the previous submission before processing the next one.
An empty submission changes direction without changing either history. -/
inductive Transfer (A B : Type) : State A B → State A B → Type where
  | observe (e : Entry A B) (bs : List (List B)) :
    Transfer A B (.inl e) (.inr (history (.inl e), bs))
  | realize (l : Exit A B) (bs : List (List A)) :
    Transfer A B (.inr l) (.inl (history (.inr l), bs))

def read (get : B → A) (s : State A B) := (history s).map (Sum.elim id get)
def write (put : A → B) (s : State A B) := (history s).map (Sum.elim put id)

/-- Project each new batch in the direction prescribed by its origin. -/
def source (get : B → A) {s t : State A B} (h : Transfer A B s t) : Delivery (read get s) (read get t) := by
  cases h with
  | observe e bs =>
    exact ⟨bs.map (List.map get), by
      simp only [read, history, List.map_append, List.map_map, Function.comp_def, Sum.elim_inr,
        ← List.map_flatten]⟩
  | realize l bs =>
    exact ⟨bs, by simp [read, history, List.map_map, Function.comp_def]⟩

def target (put : A → B) {s t : State A B} (h : Transfer A B s t) : Delivery (write put s) (write put t) := by
  cases h with
  | observe e bs =>
    exact ⟨bs, by simp [write, history, List.map_map, Function.comp_def]⟩
  | realize l bs =>
    exact ⟨bs.map (List.map put), by
      simp only [write, history, List.map_append, List.map_map, Function.comp_def, Sum.elim_inl,
        ← List.map_flatten]⟩

def pass (put : A → B) (get : B → A) : Skew (deliveries A) (deliveries B) where
  Ob := State A B
  Hom := Transfer A B
  absOb := read get
  conOb := write put
  abs := source get
  con := target put
  Enter := Entry A B
  Leave := Exit A B
  enter := Sum.inl
  leave := Sum.inr

end Delivery

/-- Two histories of one length whose entries correspond pairwise. -/
def Matched {A B : Type} (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) (a : A) (b : B), xs[i]? = some a → ys[i]? = some b → R a b

theorem Matched.maps {A B D : Type} {R : A → B → Prop} (f : D → A) (g : D → B) (h : ∀ d, R (f d) (g d))
    (ds : List D) : Matched R (ds.map f) (ds.map g) := by
  refine ⟨by simp, fun i a b ha hb => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at ha hb
  obtain ⟨d, hd, rfl⟩ := ha
  obtain ⟨d', hd', rfl⟩ := hb
  rw [hd] at hd'
  cases hd'
  exact h d

/-- Histories matched on either side of a middle one, of which the second pass has seen a part. -/
theorem Matched.chain {A B D : Type} {R : A → B → Prop} {S : B → D → Prop} {as : List A} {ms ds more : List B} {cs : List D}
    (h : Matched R as ms) (h' : Matched S ds cs) (more_eq : ds ++ more = ms) :
    cs.length ≤ as.length ∧ Matched (fun a c => ∃ b, R a b ∧ S b c) (as.take cs.length) cs := by
  subst more_eq
  have le : cs.length ≤ as.length := by rw [h.1, List.length_append, h'.1]; omega
  refine ⟨le, by rw [List.length_take]; omega, fun i a c ha hc => ?_⟩
  have hi : i < ds.length := h'.1 ▸ (List.getElem?_eq_some_iff.mp hc).1
  rw [List.getElem?_take, ite_eq_left (h'.1 ▸ hi)] at ha
  have hb := List.getElem?_eq_getElem hi
  exact ⟨_, h.2 i a _ ha (by rw [List.getElem?_append_left hi, hb]), h'.2 i _ c hb hc⟩

/-- The same where the second pass has run ahead of the first. -/
theorem Matched.chain' {A B D : Type} {R : A → B → Prop} {S : B → D → Prop} {as : List A} {ms ds more : List B} {cs : List D}
    (h : Matched R as ms) (h' : Matched S ds cs) (more_eq : ms ++ more = ds) :
    as.length ≤ cs.length ∧ Matched (fun a c => ∃ b, R a b ∧ S b c) as (cs.take as.length) := by
  subst more_eq
  have le : as.length ≤ cs.length := by rw [← h'.1, List.length_append, h.1]; omega
  refine ⟨le, by rw [List.length_take]; omega, fun i a c ha hc => ?_⟩
  have hi' : i < as.length := (List.getElem?_eq_some_iff.mp ha).1
  have hi : i < ms.length := h.1 ▸ hi'
  rw [List.getElem?_take, ite_eq_left hi'] at hc
  have hb := List.getElem?_eq_getElem hi
  exact ⟨_, h.2 i a _ ha hb, h'.2 i _ c (by rw [List.getElem?_append_left hi, hb]) hc⟩

namespace Delivery
variable {A B : Type} {R : A → B → Prop} {put : A → B} {get : B → A}

/-- At every state the two histories correspond, whichever side each entry was submitted on. -/
theorem state_matched (hput : ∀ a, R a (put a)) (hget : ∀ b, R (get b) b) (s : State A B) :
    Matched R (read get s) (write put s) :=
  Matched.maps _ _ (fun | .inl a => hput a | .inr b => hget b) (history s)

/-- Along every run they correspond batch by batch. -/
theorem Transfer.matched (hput : ∀ a, R a (put a)) (hget : ∀ b, R (get b) b) {s t : State A B} (h : Transfer A B s t) :
    Matched (Matched R) (source get h).val (target put h).val := by
  cases h with
  | observe e bs =>
    have := Matched.maps (R := Matched R) (List.map get) (fun b => b)
      (fun b => by simpa using Matched.maps get (fun b => b) hget b) bs
    simpa [source, target] using this
  | realize l bs =>
    have := Matched.maps (R := Matched R) (fun b => b) (List.map put)
      (fun b => by simpa using Matched.maps (fun a => a) put hput b) bs
    simpa [source, target] using this
end Delivery

/-- Visit exactly the reached target state. The connecting run must be the identity. -/
def ExactObservable {A C : Comp} (P : Skew A C) : Prop :=
  ∀ (e : P.Enter) {z : C.Ob} (f : C.Hom (P.conOb (P.enter e)) z),
    ∃ (l : P.Leave) (g : P.Hom (P.enter e) (P.leave l)) (k : C.Hom z (P.conOb (P.leave l))),
      P.con g = C.comp f k ∧ z = P.conOb (P.leave l) ∧ HEq k (C.id z)

/-- Visit exactly the reached source state, even for a lossy compiler pass. -/
def ExactRealizable {A C : Comp} (P : Skew A C) : Prop :=
  ∀ (l : P.Leave) {z : A.Ob} (f : A.Hom (P.absOb (P.leave l)) z),
    ∃ (e : P.Enter) (g : P.Hom (P.leave l) (P.enter e)) (k : A.Hom z (P.absOb (P.enter e))),
      P.abs g = A.comp f k ∧ z = P.absOb (P.enter e) ∧ HEq k (A.id z)

section
variable {A M C : Comp} {P : Skew A C} {U : Skew A M} {L : Skew M C}

theorem ExactObservable.observable (h : ExactObservable P) : Observable P := by
  intro e z f
  obtain ⟨l, g, k, hk, _⟩ := h e f
  exact ⟨l, g, k, hk⟩

theorem ExactRealizable.realizable (h : ExactRealizable P) : Realizable P := by
  intro l z f
  obtain ⟨e, g, k, hk, _⟩ := h l f
  exact ⟨e, g, k, hk⟩

theorem ExactObservable.comp (hU : ExactObservable U) (hL : ExactObservable L) :
    ExactObservable (Skew.comp U L) := by
  rintro ⟨eu, el, fl⟩ z f
  obtain ⟨ll, g, k, hk⟩ := hL el f
  obtain ⟨lu, h, d, hd, _⟩ := hU eu (M.comp fl (L.abs g))
  exact ⟨⟨lu, ll, d⟩, ofRoundTrip fl d h g hd.symm, k, hk⟩

theorem ExactRealizable.comp (hU : ExactRealizable U) (hL : ExactRealizable L) :
    ExactRealizable (Skew.comp U L) := by
  rintro ⟨lu, ll, dr⟩ z f
  obtain ⟨eu, g, k, hk⟩ := hU lu f
  obtain ⟨el, h, fl, hf, _⟩ := hL ll (M.comp dr (U.con g))
  exact ⟨⟨eu, el, fl⟩, ofReturnTrip dr fl g h hf.symm, k, hk⟩
end

section
variable {X W V : Type} {R : X → W → Prop} {S : X → V → Prop}

def Split.toSkew (p : Split R S) (x : X) : Skew (witnesses R x) (witnesses S x) :=
  Delivery.pass (fun w => ⟨p.lift x w.1, p.complete x w.1 w.2⟩)
    (fun v => ⟨p.extract x v.1, p.sound x v.1 v.2⟩)

theorem observable_toSkew (p : Split R S) (x : X) : ExactObservable (p.toSkew x) := by
  intro e z f
  obtain ⟨bs, h⟩ := f
  let out := (Delivery.history (.inl e), bs)
  let g : (p.toSkew x).Hom ((p.toSkew x).enter e) ((p.toSkew x).leave out) :=
    Delivery.Transfer.observe e bs
  have hz : z = (p.toSkew x).conOb ((p.toSkew x).leave out) :=
    h.symm.trans ((p.toSkew x).con g).property
  subst hz
  exact ⟨out, g, (witnesses S x).id _, ((witnesses S x).comp_id ((p.toSkew x).con g)).symm, rfl, HEq.rfl⟩

theorem realizable_toSkew (p : Split R S) (x : X) : ExactRealizable (p.toSkew x) := by
  intro l z f
  obtain ⟨bs, h⟩ := f
  let out := (Delivery.history (.inr l), bs)
  let g : (p.toSkew x).Hom ((p.toSkew x).leave l) ((p.toSkew x).enter out) :=
    Delivery.Transfer.realize l bs
  have hz : z = (p.toSkew x).absOb ((p.toSkew x).enter out) :=
    h.symm.trans ((p.toSkew x).abs g).property
  subst hz
  exact ⟨out, g, (witnesses R x).id _, ((witnesses R x).comp_id ((p.toSkew x).abs g)).symm, rfl, HEq.rfl⟩
end

/-- The two schedules have the same endpoints. A replacement by one big batch
would lose the intermediate boundary and violate the coherence equation. -/
#tooth delivery_batch_boundaries :
    ∃ f g : (deliveries Nat).Hom [] [1, 2], f ≠ g := by
  refine ⟨⟨[[1], [2]], rfl⟩, ⟨[[1, 2]], rfl⟩, ?_⟩
  intro h
  have bad : [[1], [2]] = [[1, 2]] := congrArg Subtype.val h
  contradiction

#tooth delivery_cannot_rewrite :
    ¬ Nonempty ((deliveries Nat).Hom [1] [2]) := by
  rintro ⟨bs, h⟩
  simp at h

/-- A pair of identity passes agrees on the entire delivered history. The
composition still rejects merging two batches on just one side. -/
#tooth skew_rejects_rebatch :
    let U := Delivery.pass (id : Nat → Nat) id
    let e : U.Ob := .inl ([], [])
    let a : U.Ob := .inr ([], [[1], [2]])
    let b : U.Ob := .inr ([], [[1, 2]])
    let u : U.Hom e a := Delivery.Transfer.observe ([], []) [[1], [2]]
    let l : U.Hom e b := Delivery.Transfer.observe ([], []) [[1, 2]]
    let f : (deliveries Nat).Hom (U.conOb e) (U.absOb e) := ⟨[], rfl⟩
    let d : (deliveries Nat).Hom (U.absOb b) (U.conOb a) := ⟨[], rfl⟩
    ¬ ∃ g : JoinedHom U U (flushed U U (u := e) (l := e) f) (drained U U (u := a) (l := b) d),
      g.u = u ∧ g.l = l := by
  intro U e a b u l f d h
  have bad : [[1, 2]] = [[1], [2]] :=
    congrArg Subtype.val ((companion_conjoint (U := U) (L := U) f d u l).mp h)
  contradiction

/-! ### What a run of an eliminating pass carries

Any two maps of witnesses would give a pass that can be left and entered. What elimination adds is the relation
between the two histories: each source witness and the target witness delivered with it are one assignment, read at
the words of the one circuit and of the other. -/

section
variable {keep keep' : List Nat} {c c' c'' : SlabCall.Circuit} {kept kept' : Array Nat}

/-- `w` is a witness of `c` and `v` one of what elimination with compaction leaves of it, and they are the same
assignment: an eliminated word of `w` is its form over the others, and every word that the eliminated circuit still
reads and that has no form is in `v` at its rank. -/
structure Eliminated (keep : List Nat) (c : SlabCall.Circuit) (kept : Array Nat) (w v : Nat → BitVec 64) : Prop where
  solved : ∀ i e, (SlabLinElim.elimSubst keep c).get i = some e → w i = e.eval w
  carried : ∀ c₁, SlabLinElim.elim keep c = some c₁ → ∀ i ∈ c₁.readWords, (SlabLinElim.elimSubst keep c).get i = none →
    kept.getD (c₁.rank.getD i 0) 0 = i ∧ v (c₁.rank.getD i 0) = w i

theorem elimCompact_parts (h : SlabLinElim.elimCompact keep c = some (c', kept)) :
    ∃ c₁, SlabLinElim.elim keep c = some c₁ ∧ c₁.compact = some c' ∧ kept = c₁.keep := by
  simp only [SlabLinElim.elimCompact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨c₁, h₁, c₂, h₂, rfl, rfl⟩ := h
  exact ⟨c₁, h₁, h₂, rfl⟩

private theorem kept_rank (h : SlabLinElim.elimCompact keep c = some (c', kept)) {c₁ : SlabCall.Circuit}
    (h₁ : SlabLinElim.elim keep c = some c₁) {i : Nat} (hi : i ∈ c₁.readWords) : kept.getD (c₁.rank.getD i 0) 0 = i := by
  obtain ⟨_, h₁', h₂, rfl⟩ := elimCompact_parts h
  rw [h₁] at h₁'
  cases h₁'
  unfold SlabCall.Circuit.compact at h₂
  by_cases ok : c₁.compactOk = true
  · unfold SlabCall.Circuit.compactOk at ok
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
    exact ok.2 i hi
  · simp [ok] at h₂

/-- The witness put back from `v` corresponds to `v`. -/
theorem eliminated_view (h : SlabLinElim.elimCompact keep c = some (c', kept)) {pub : List (BitVec 64)}
    {v : Nat → BitVec 64} (hv : c'.Sat pub v) :
    Eliminated keep c kept (SlabLinElim.elimCompactView keep c v) v := by
  have sat := SlabLinElim.elimCompact_sound h pub v hv
  refine ⟨fun i e he => (SlabLinElim.elimSubst_holds keep c pub _ sat i e he).symm, fun c₁ h₁ i hi hn => ⟨kept_rank h h₁ hi, ?_⟩⟩
  unfold SlabLinElim.elimCompactView
  rw [h₁]
  exact (SlabLinElim.Subst.view_none hn fun i => v (c₁.rank.getD i 0)).symm

/-- `w` corresponds to what is read of it at the kept words. -/
theorem eliminated_kept (h : SlabLinElim.elimCompact keep c = some (c', kept)) {pub : List (BitVec 64)}
    {w : Nat → BitVec 64} (hw : c.Sat pub w) : Eliminated keep c kept w fun k => w (kept.getD k 0) :=
  ⟨fun i e he => (SlabLinElim.elimSubst_holds keep c pub w hw i e he).symm,
    fun _ h₁ _ hi _ => ⟨kept_rank h h₁ hi, congrArg w (kept_rank h h₁ hi)⟩⟩

/-- **Every call has the arguments and the results it had**: elimination gives no form to a word of a call port. -/
theorem Eliminated.calls {w v : Nat → BitVec 64} (r : Eliminated keep c kept w v) {c₁ : SlabCall.Circuit}
    (h₁ : SlabLinElim.elim keep c = some c₁) {b : SlabCall.CallBlock} (hb : b ∈ c.calls) {f : SlabCall.Family}
    (hf : f ∈ b.families) {n : Nat} (hn : n < f.count) :
    (f.inWords n).map w = ((f.inWords n).map (c₁.rank.getD · 0)).map v ∧
      (f.outWords n).map w = ((f.outWords n).map (c₁.rank.getD · 0)).map v := by
  have port : ∀ i ∈ f.inWords n ++ f.outWords n, w i = v (c₁.rank.getD i 0) := by
    intro i hi
    unfold SlabLinElim.elim SlabLinElim.elimWith at h₁
    split at h₁
    · rename_i ok
      have read : i ∈ c₁.readWords := by
        cases h₁
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        exact List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, hi⟩⟩⟩
      refine (r.carried c₁ ?_ i read ((SlabLinElim.elimOk_facts ok).ports hb hf hn i hi)).2.symm
      unfold SlabLinElim.elim SlabLinElim.elimWith
      rw [ite_eq_left ok, h₁]
    · cases h₁
  simp only [List.map_map]
  exact ⟨List.map_congr_left fun i hi => port i (List.mem_append_left _ hi),
    List.map_congr_left fun i hi => port i (List.mem_append_right _ hi)⟩

/-- The relation on delivered witnesses. -/
abbrev elimRel (_h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64))
    (w : {w // c.Sat pub w}) (v : {v // c'.Sat pub v}) : Prop := Eliminated keep c kept w.1 v.1

theorem elim_state (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64))
    (s : ((elimSplit h).toSkew pub).Ob) :
    Matched (elimRel h pub) (((elimSplit h).toSkew pub).absOb s) (((elimSplit h).toSkew pub).conOb s) :=
  Delivery.state_matched (R := elimRel h pub) (fun w => eliminated_kept h w.2) (fun v => eliminated_view h v.2) s

/-- Batch by batch, a run of the pass delivers on both sides the same assignments. -/
theorem elim_run (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64))
    {s t : ((elimSplit h).toSkew pub).Ob} (g : ((elimSplit h).toSkew pub).Hom s t) :
    Matched (Matched (elimRel h pub)) (((elimSplit h).toSkew pub).abs g).val (((elimSplit h).toSkew pub).con g).val :=
  Delivery.Transfer.matched (R := elimRel h pub) (fun w => eliminated_kept h w.2) (fun v => eliminated_view h v.2) g

/-- **Whatever is delivered to the eliminated circuit is a delivery to the circuit**, stopping where the target stopped,
batch for batch, each source witness the assignment its target witness is. -/
theorem observable_elim (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64)) :
    ExactObservable ((elimSplit h).toSkew pub) ∧
    ∀ l, Matched (elimRel h pub) (((elimSplit h).toSkew pub).absOb (((elimSplit h).toSkew pub).leave l))
      (((elimSplit h).toSkew pub).conOb (((elimSplit h).toSkew pub).leave l)) :=
  ⟨observable_toSkew _ pub, fun _ => elim_state h pub _⟩

theorem realizable_elim (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64)) :
    ExactRealizable ((elimSplit h).toSkew pub) ∧
    ∀ e, Matched (elimRel h pub) (((elimSplit h).toSkew pub).absOb (((elimSplit h).toSkew pub).enter e))
      (((elimSplit h).toSkew pub).conOb (((elimSplit h).toSkew pub).enter e)) :=
  ⟨realizable_toSkew _ pub, fun _ => elim_state h pub _⟩

/-- Through two eliminations there is one witness of the middle circuit that is both. -/
abbrev elimRel₂ (h : SlabLinElim.elimCompact keep c = some (c', kept)) (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept'))
    (pub : List (BitVec 64)) (w : {w // c.Sat pub w}) (v : {v // c''.Sat pub v}) : Prop :=
  ∃ m, elimRel h pub w m ∧ elimRel h' pub m v

/-- A word that neither elimination solves and that both results read is in the last witness, at its rank there. -/
theorem elimRel₂.carried {h : SlabLinElim.elimCompact keep c = some (c', kept)}
    {h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')} {pub : List (BitVec 64)}
    {w : {w // c.Sat pub w}} {v : {v // c''.Sat pub v}} (r : elimRel₂ h h' pub w v) {c₁ c₂ : SlabCall.Circuit}
    (h₁ : SlabLinElim.elim keep c = some c₁) (h₂ : SlabLinElim.elim keep' c' = some c₂) {i : Nat}
    (hi : i ∈ c₁.readWords) (hn : (SlabLinElim.elimSubst keep c).get i = none)
    (hi' : c₁.rank.getD i 0 ∈ c₂.readWords) (hn' : (SlabLinElim.elimSubst keep' c').get (c₁.rank.getD i 0) = none) :
    v.1 (c₂.rank.getD (c₁.rank.getD i 0) 0) = w.1 i := by
  obtain ⟨m, a, b⟩ := r
  exact (b.carried c₂ h₂ _ hi' hn').2.trans (a.carried c₁ h₁ i hi hn).2

/-- Two eliminations, the second on what the first left, composed as skew passes, can be left as one. At an exit the
first may have been given more than the second has taken; what the second has taken is, in order, a witness of `c`
and the same assignment in `c''`. -/
theorem observable_elim_comp (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    let P := Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)
    ExactObservable P ∧ ∀ l, (P.conOb (P.leave l)).length ≤ (P.absOb (P.leave l)).length ∧
      Matched (elimRel₂ h h' pub) ((P.absOb (P.leave l)).take (P.conOb (P.leave l)).length) (P.conOb (P.leave l)) :=
  ⟨ExactObservable.comp (observable_toSkew _ pub) (observable_toSkew _ pub),
    fun ⟨_, _, d⟩ => (elim_state h pub _).chain (elim_state h' pub _) d.property⟩

/-- At an entrance the second may be ahead; what the first was given is, in order, in both. -/
theorem realizable_elim_comp (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    let P := Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)
    ExactRealizable P ∧ ∀ e, (P.absOb (P.enter e)).length ≤ (P.conOb (P.enter e)).length ∧
      Matched (elimRel₂ h h' pub) (P.absOb (P.enter e)) ((P.conOb (P.enter e)).take (P.absOb (P.enter e)).length) :=
  ⟨ExactRealizable.comp (realizable_toSkew _ pub) (realizable_toSkew _ pub),
    fun ⟨_, _, f⟩ => (elim_state h pub _).chain' (elim_state h' pub _) f.property⟩

/-- Every delivered target at an exit determines a source at the same index,
even when the first pass has an undelivered suffix. -/
theorem elimRel₂.at_exit (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    let P := Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)
    ∀ (l : P.Leave),
      let ws : List {w // c.Sat pub w} := P.absOb (P.leave l)
      let vs : List {v // c''.Sat pub v} := P.conOb (P.leave l)
      ∀ (i : Nat) (v : {v // c''.Sat pub v}),
      vs[i]? = some v →
      ∃ w, ws[i]? = some w ∧ elimRel₂ h h' pub w v := by
  intro P l ws vs i v hv
  obtain ⟨le, matched⟩ := (observable_elim_comp h h' pub).2 l
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  change Matched (elimRel₂ h h' pub) (ws.take vs.length) vs at matched
  have bound : i < ws.length := Nat.lt_of_lt_of_le hi le
  have hw := List.getElem?_eq_getElem bound
  refine ⟨_, hw, matched.2 i _ v ?_ hv⟩
  rw [List.getElem?_take, ite_eq_left hi]
  exact hw

/-- On entry the second pass can be ahead. Every submitted source already
has its own target and a common intermediate witness at that index. -/
theorem elimRel₂.at_entry (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    let P := Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)
    ∀ (e : P.Enter),
      let ws : List {w // c.Sat pub w} := P.absOb (P.enter e)
      let vs : List {v // c''.Sat pub v} := P.conOb (P.enter e)
      ∀ (i : Nat) (w : {w // c.Sat pub w}),
      ws[i]? = some w →
      ∃ v, vs[i]? = some v ∧ elimRel₂ h h' pub w v := by
  intro P e ws vs i w hw
  obtain ⟨le, matched⟩ := (realizable_elim_comp h h' pub).2 e
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  change Matched (elimRel₂ h h' pub) ws (vs.take ws.length) at matched
  have bound : i < vs.length := Nat.lt_of_lt_of_le hi le
  have hv := List.getElem?_eq_getElem bound
  refine ⟨_, hv, matched.2 i w _ hw ?_⟩
  rw [List.getElem?_take, ite_eq_left hi]
  exact hv
end

namespace ElimExample
open Dsig.Compiler.SlabCircuit

/-- `w₁ = w₀ ⊕ 5`, `w₂ = w₀ >>> 1` and the published `w₃ = w₁ ∧ w₂`. -/
def pair : SlabCall.Circuit :=
  ⟨{ numWords := 4, pubIoWords := [3],
     andRows := [.eqLin (.word 1) ((SlabLin.word 0).xor (.const 5)), .eqLin (.word 2) (.shift 0 (.srl 1)),
       ⟨.word 1, .word 2, .word 3⟩] }, []⟩

/-- With `w₂` kept the first elimination solves `w₁` alone; the second solves `w₂`, now word 1, and leaves the AND. -/
#tooth eliminated_twice :
    ((SlabLinElim.elimCompact [2] pair).map fun p => (p.2, p.1.base.numWords, p.1.base.andRows.length)) = some (#[0, 2, 3], 3, 2) ∧
    (((SlabLinElim.elimCompact [2] pair).bind fun p => SlabLinElim.elimCompact [] p.1).map
      fun p => (p.2, p.1.base.numWords, p.1.base.andRows.length)) = some (#[0, 2], 2, 1) := by
  decide +kernel

private theorem runs : (SlabLinElim.elim [2] pair).isSome = true := by decide +kernel
private theorem solves : ((SlabLinElim.elimSubst [2] pair).get 1).isSome = true := by decide +kernel

/-- A target witness with another `w₀` is not the source's, and neither is a source whose `w₁` is not `w₀ ⊕ 5`. A pass
that put back the wrong word would relate such a pair. -/
#tooth wrong_witness_unrelated :
    ¬ Eliminated [2] pair #[0, 2, 3] (fun i => if i = 1 then 5 else 0) (fun k => if k = 0 then 1 else 0) ∧
    ¬ Eliminated [2] pair #[0, 2, 3] (fun _ => 0) (fun _ => 0) :=
  ⟨fun r => absurd (r.carried _ (Option.some_get runs).symm 0 (by decide +kernel) (by decide +kernel)).2 (by decide +kernel),
    fun r => absurd (r.solved 1 _ (Option.some_get solves).symm) (by decide +kernel)⟩

end ElimExample

/-! ## Arms before their branch -/

section
variable {Cell Val : Type} [DecidableEq Cell]

abbrev Store (Cell Val : Type) := Cell → Val

/-- The arm changes no cell outside `T`. -/
def Frame (T : List Cell) (arm : Store Cell Val → Option (Store Cell Val)) : Prop :=
  ∀ s s', arm s = some s' → ∀ x, x ∉ T → s' x = s x

def branch (c : Store Cell Val → Bool) (t e : Store Cell Val → Option (Store Cell Val)) (s : Store Cell Val) :
    Option (Store Cell Val) := if c s then t s else e s

/-- **Both arms, then a selection** on the cells either may have changed; every other cell is the one before. -/
def spec (T : List Cell) (c : Store Cell Val → Bool) (t e : Store Cell Val → Option (Store Cell Val)) (s : Store Cell Val) :
    Option (Store Cell Val) :=
  (t s).bind fun st => (e s).map fun se => fun x => if x ∈ T then if c s then st x else se x else s x

variable {T : List Cell} {c : Store Cell Val → Bool} {t e : Store Cell Val → Option (Store Cell Val)}

/-- Whatever both arms and the selection give is what the branch gives. -/
theorem spec_sound (ht : Frame T t) (he : Frame T e) {s s' : Store Cell Val} (h : spec T c t e s = some s') :
    branch c t e s = some s' := by
  obtain ⟨st, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨se, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold branch
  cases hc : c s
  · simp only [Bool.false_eq_true, ↓reduceIte, h2, Option.some.injEq]
    funext x
    split
    · rfl
    · rename_i hx; exact he s se h2 x hx
  · simp only [↓reduceIte, h1, Option.some.injEq]
    funext x
    split
    · rfl
    · rename_i hx; exact ht s st h1 x hx

/-- It gives something exactly when **both** arms do. -/
theorem spec_isSome (s : Store Cell Val) : (spec T c t e s).isSome = ((t s).isSome && (e s).isSome) := by
  unfold spec
  cases t s <;> cases e s <;> rfl

/-- **Arms that cannot fail may run before their branch.** -/
theorem spec_eq (ht : Frame T t) (he : Frame T e) {s : Store Cell Val} (h1 : (t s).isSome) (h2 : (e s).isSome) :
    spec T c t e s = branch c t e s := by
  have h : (spec T c t e s).isSome = true := by rw [spec_isSome, h1, h2]; rfl
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.1 h
  rw [hs, spec_sound ht he hs]
end

/-- **With a check in an arm the branch has runs that both arms do not**: `if x ≠ 0 then check (x ≠ 0)`. -/
theorem trap_refuted : ∃ (t e : Store Unit Nat → Option (Store Unit Nat)) (c : Store Unit Nat → Bool) (s : Store Unit Nat),
    Frame [()] t ∧ Frame [()] e ∧ (branch c t e s).isSome = true ∧ spec [()] c t e s = none :=
  ⟨fun s => if s () = 0 then none else some s, some, fun s => s () != 0, fun _ => 0,
    fun _ _ _ x hx => absurd (List.mem_singleton.2 rfl) hx, fun _ _ _ x hx => absurd (List.mem_singleton.2 rfl) hx, rfl, rfl⟩

section
variable {Cell Val : Type} [DecidableEq Cell]

def put (s : Store Cell Val) (a : Cell) (v : Val) : Store Cell Val := fun x => if x = a then v else s x

/-- A load moves before stores that do not alias it. -/
theorem load_before_store (s : Store Cell Val) (ws : List (Cell × Val)) (x : Cell) (h : ∀ w ∈ ws, w.1 ≠ x) :
    (ws.foldl (fun s w => put s w.1 w.2) s) x = s x := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ fun v hv => h v (List.mem_cons_of_mem _ hv)]
    exact ite_eq_right (h w (List.mem_cons_self ..)).symm

/-- Before one that does alias it, it reads another value. -/
theorem alias_refuted {a : Cell} {v w : Val} (h : v ≠ w) : put (fun _ => w) a v a ≠ (fun _ : Cell => w) a := by
  simp [put, h]
end

#assert_std_axioms companion_conjoint observable_comp realizable_comp Split.iff elimSplit observable_elim_comp realizable_elim_comp
  ExactObservable.observable ExactRealizable.realizable observable_toSkew realizable_toSkew observable_elim realizable_elim
  Delivery.state_matched Delivery.Transfer.matched elimCompact_parts eliminated_view eliminated_kept Eliminated.calls elim_state elim_run
  elimRel₂.carried elimRel₂.at_exit elimRel₂.at_entry ElimExample.eliminated_twice ElimExample.wrong_witness_unrelated
  delivery_batch_boundaries delivery_cannot_rewrite skew_rejects_rebatch spec_sound spec_isSome spec_eq
  trap_refuted load_before_store alias_refuted

end Dsig.Compiler.SkewPass
