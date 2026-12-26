-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabLinElim
import Dsig.Tactics.StdAxioms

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

For a statement `x`, the witnesses of a relation are the states of a computation in which a run goes from any
witness to any other (`witnesses`): a pass of witnesses has no states between its ends. A `Split` is then a skew
pass whose states are the target's witnesses, read in the source by `extract`, entered and left at every one
(`Split.toSkew`). It can be left from every entrance whatever the target has run to, and entered from every
exit whatever the source has run to, because `complete` lifts each source witness (`observable_toSkew`,
`realizable_toSkew`). Linear elimination has both (`observable_elim`, `realizable_elim`), and so does a chain of
two of them composed as skew passes (`observable_elim_comp`, `realizable_elim_comp`). -/

/-- The witnesses of `R` at `x`, any one reaching any other. -/
def witnesses {X W : Type} (R : X → W → Prop) (x : X) : Comp where
  Ob := {w // R x w}
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section
variable {X W V : Type} {R : X → W → Prop} {S : X → V → Prop}

/-- A pass of witnesses at `x` as a skew pass: a state is a witness of the target, read in the source by `extract`. -/
def Split.toSkew (p : Split R S) (x : X) : Skew (witnesses R x) (witnesses S x) where
  Ob := {v // S x v}
  Hom _ _ := Unit
  absOb v := ⟨p.extract x v.1, p.sound x v.1 v.2⟩
  conOb v := v
  abs _ := ()
  con _ := ()
  Enter := {v // S x v}
  Leave := {v // S x v}
  enter v := v
  leave v := v

theorem observable_toSkew (p : Split R S) (x : X) : Observable (p.toSkew x) :=
  fun _ {z} _ => ⟨z, (), (), rfl⟩

theorem realizable_toSkew (p : Split R S) (x : X) : Realizable (p.toSkew x) :=
  fun _ {z} _ => ⟨⟨p.lift x z.1, p.complete x z.1 z.2⟩, (), (), rfl⟩
end

section
variable {keep keep' : List Nat} {c c' c'' : SlabCall.Circuit} {kept kept' : Array Nat}

theorem observable_elim (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64)) :
    Observable ((elimSplit h).toSkew pub) :=
  observable_toSkew _ pub

theorem realizable_elim (h : SlabLinElim.elimCompact keep c = some (c', kept)) (pub : List (BitVec 64)) :
    Realizable ((elimSplit h).toSkew pub) :=
  realizable_toSkew _ pub

/-- Two eliminations, the second on what the first left, composed as skew passes, can be left as one. -/
theorem observable_elim_comp (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    Observable (Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)) :=
  observable_comp (observable_toSkew _ pub) (observable_toSkew _ pub)

theorem realizable_elim_comp (h : SlabLinElim.elimCompact keep c = some (c', kept))
    (h' : SlabLinElim.elimCompact keep' c' = some (c'', kept')) (pub : List (BitVec 64)) :
    Realizable (Skew.comp ((elimSplit h).toSkew pub) ((elimSplit h').toSkew pub)) :=
  realizable_comp (realizable_toSkew _ pub) (realizable_toSkew _ pub)
end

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
  spec_sound spec_isSome spec_eq
  trap_refuted load_before_store alias_refuted

end Dsig.Compiler.SkewPass
