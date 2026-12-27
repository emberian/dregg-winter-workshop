import Dsig.Prelude.CollisionIn
import PanZk.Bushel.Authmesh
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.CapGraph` — capabilities in slots, and how an object comes to hold one

An `AuthGrant` says what its holder may do for its root. This module says where grants live and
how they move. Every object has a `CapNode`: numbered slots, each empty or holding a `CapSlot`,
a grant with the identity of its derivation. An object's authority over another is exactly the
slots of its node whose grant is rooted at the other (`CapSys.edge`).

Four turns change a `CapSys`, each taken by one object on its own node's contents.

* `mintSlot`: an object puts the grant it holds on itself in an empty slot of its own.
* `delegateSlot`: an object that holds a capability `c` and a capability to a recipient puts an
  attenuation of `c` in an empty slot of the recipient. This is the only way a capability
  reaches another object, and it takes a capability to that object.
* `revokeSlot`: an object empties every slot, anywhere, derived from one of its capabilities.
* `dropSlot`: an object empties one of its own slots.

`invokeViaSlot` reads a slot: the grant it holds, when the grant is the caller's, permits the
operation and covers the target.

* **`step_edge`**: an edge present after a turn was present before, or is an object's edge to
  itself made by `mint`, or runs from the recipient of a `delegate` to an object its actor
  already held, the actor holding the recipient too. Only connectivity begets connectivity.
* **`only_connectivity_begets_connectivity`**: if no member of `G` holds a capability to
  `target`, and every turn that delegates into `G` is taken by a member of `G`, then after any
  such run no member of `G` holds one, and no slot of a member invokes `target`
  (`confined_cannot_invoke`).
* **`isolated_component_never_connects`**: if no capability crosses the boundary of `G` in either
  direction, none does after any turns by anyone. An object with no path to `target` in the
  capability graph never acquires one (`isolated_never_holds`).
* **`three_party_introduction_sound`**: Alice holds a capability to Bob and one to Carol. Her
  `delegate` leaves in Carol's slot an attenuation rooted at Bob. Carol invokes Bob through it
  exactly on what the attenuation permits and covers, which Alice's capability also permits and
  covers, and no other slot of any node changes: Bob takes no turn and gains nothing.
* **`introduction_revoked`**: Alice's `revoke` of her capability empties Carol's slot.
* `slot_invocation_acts_for_root` and `no_edge_no_authority` carry both facts to `AuthCtx`: the
  context of an accepted slot invocation acts for the root of its grant, and an object with no
  edge to `b` acts for `b` on nothing. -/

namespace PanZk.Bushel

set_option autoImplicit false

/-- A capability in a slot: the grant, the identity of this derivation, and the identities of
the capabilities it was derived from. -/
structure CapSlot where
  id : Nat
  ancestors : List Nat
  grant : AuthGrant

/-- The slots of one object. -/
abbrev CapNode := Nat → Option CapSlot

/-- The slots of every object, and the next unused derivation identity. -/
structure CapSys where
  nodes : PrincipalId → CapNode
  next : Nat

namespace CapSys

private theorem sel_pos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

private theorem sel_neg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

/-- `a` holds a capability to `b`. -/
def edge (S : CapSys) (a b : PrincipalId) : Prop :=
  ∃ s c, S.nodes a s = some c ∧ c.grant.root = b

/-- Fill one slot with a new derivation. -/
def put (S : CapSys) (a : PrincipalId) (s : Nat) (c : CapSlot) : CapSys where
  nodes := fun a' s' => if a' = a ∧ s' = s then some c else S.nodes a' s'
  next := S.next + 1

theorem put_nodes (S : CapSys) (a : PrincipalId) (s : Nat) (c : CapSlot) (x : PrincipalId)
    (s' : Nat) (c' : CapSlot) (h : (S.put a s c).nodes x s' = some c') :
    (x = a ∧ s' = s ∧ c' = c) ∨ S.nodes x s' = some c' := by
  have h' : (if x = a ∧ s' = s then some c else S.nodes x s') = some c' := h
  by_cases hc : x = a ∧ s' = s
  · rw [sel_pos hc] at h'
    exact .inl ⟨hc.1, hc.2, (Option.some.inj h').symm⟩
  · rw [sel_neg hc] at h'
    exact .inr h'

theorem put_self (S : CapSys) (a : PrincipalId) (s : Nat) (c : CapSlot) :
    (S.put a s c).nodes a s = some c := by
  show (if a = a ∧ s = s then some c else S.nodes a s) = some c
  rw [sel_pos ⟨rfl, rfl⟩]

theorem put_other (S : CapSys) (a : PrincipalId) (s : Nat) (c : CapSlot) (x : PrincipalId)
    (s' : Nat) (h : ¬ (x = a ∧ s' = s)) : (S.put a s c).nodes x s' = S.nodes x s' := by
  show (if x = a ∧ s' = s then some c else S.nodes x s') = S.nodes x s'
  rw [sel_neg h]

/-! ## The turns -/

/-- An object puts the grant it holds on itself in an empty slot of its own. -/
def mintSlot (S : CapSys) (actor : PrincipalId) (slot : Nat) : Option CapSys :=
  match S.nodes actor slot with
  | none => some (S.put actor slot ⟨S.next, [], AuthGrant.self actor⟩)
  | some _ => none

/-- `actor` holds `c` in `capSlot` and a capability to a recipient in `viaSlot`. It puts
`child`, an attenuation of `c` held by the recipient, in the recipient's empty `dstSlot`. -/
def delegateSlot (S : CapSys) (actor : PrincipalId) (capSlot viaSlot : Nat) (child : AuthGrant)
    (dstSlot : Nat) : Option CapSys :=
  match S.nodes actor capSlot with
  | none => none
  | some c =>
    match S.nodes actor viaSlot with
    | none => none
    | some v =>
      if Attenuates child c.grant ∧ c.grant.holder = actor ∧ child.holder = v.grant.root ∧
          (S.nodes v.grant.root dstSlot).isNone = true then
        some (S.put v.grant.root dstSlot ⟨S.next, c.id :: c.ancestors, child⟩)
      else none

/-- Empty a slot whose capability derives from `id`. -/
def prune (id : Nat) : Option CapSlot → Option CapSlot
  | none => none
  | some x => if id ∈ x.ancestors then none else some x

theorem prune_some (id : Nat) (o : Option CapSlot) (x : CapSlot) (h : prune id o = some x) :
    o = some x ∧ id ∉ x.ancestors := by
  cases o with
  | none => cases h
  | some y =>
    have h' : (if id ∈ y.ancestors then none else some y) = some x := h
    by_cases hm : id ∈ y.ancestors
    · rw [sel_pos hm] at h'
      cases h'
    · rw [sel_neg hm] at h'
      cases h'
      exact ⟨rfl, hm⟩

/-- `actor` empties every slot, of every object, derived from the capability in its `slot`. Its
own capability stays. -/
def revokeSlot (S : CapSys) (actor : PrincipalId) (slot : Nat) : Option CapSys :=
  match S.nodes actor slot with
  | none => none
  | some c => some { nodes := fun a s => prune c.id (S.nodes a s), next := S.next }

/-- `actor` empties one of its own slots. -/
def dropSlot (S : CapSys) (actor : PrincipalId) (slot : Nat) : CapSys where
  nodes := fun a s => if a = actor ∧ s = slot then none else S.nodes a s
  next := S.next

/-- **Invoke through a slot.** The grant in `actor`'s `slot`, when it is `actor`'s, permits
operation `bit` and covers the target `t`. -/
def invokeViaSlot (S : CapSys) (actor : PrincipalId) (slot : Nat) (t : Target) (bit : Nat) :
    Option AuthGrant :=
  match S.nodes actor slot with
  | none => none
  | some c =>
    if c.grant.holder = actor ∧ c.grant.permits bit = true ∧ c.grant.scope.covers t = true then
      some c.grant
    else none

theorem mintSlot_eq_some (S : CapSys) (actor : PrincipalId) (slot : Nat) (S' : CapSys)
    (h : S.mintSlot actor slot = some S') :
    S.nodes actor slot = none ∧ S' = S.put actor slot ⟨S.next, [], AuthGrant.self actor⟩ := by
  unfold mintSlot at h
  cases hn : S.nodes actor slot with
  | some c => simp [hn] at h
  | none =>
    simp only [hn] at h
    cases h
    exact ⟨rfl, rfl⟩

theorem delegateSlot_eq_some (S : CapSys) (actor : PrincipalId) (cs vs : Nat) (child : AuthGrant)
    (ds : Nat) (S' : CapSys) (h : S.delegateSlot actor cs vs child ds = some S') :
    ∃ c v, S.nodes actor cs = some c ∧ S.nodes actor vs = some v ∧ Attenuates child c.grant ∧
      c.grant.holder = actor ∧ child.holder = v.grant.root ∧ S.nodes v.grant.root ds = none ∧
      S' = S.put v.grant.root ds ⟨S.next, c.id :: c.ancestors, child⟩ := by
  unfold delegateSlot at h
  cases hc : S.nodes actor cs with
  | none => simp [hc] at h
  | some c =>
    cases hv : S.nodes actor vs with
    | none => simp [hc, hv] at h
    | some v =>
      simp only [hc, hv] at h
      split at h
      · rename_i hcond
        cases h
        exact ⟨c, v, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1,
          Option.isNone_iff_eq_none.mp hcond.2.2.2, rfl⟩
      · cases h

theorem delegateSlot_some (S : CapSys) (actor : PrincipalId) (cs vs : Nat) (child : AuthGrant)
    (ds : Nat) (c v : CapSlot) (hc : S.nodes actor cs = some c) (hv : S.nodes actor vs = some v)
    (hatt : Attenuates child c.grant) (hh : c.grant.holder = actor)
    (hch : child.holder = v.grant.root) (hfree : S.nodes v.grant.root ds = none) :
    S.delegateSlot actor cs vs child ds =
      some (S.put v.grant.root ds ⟨S.next, c.id :: c.ancestors, child⟩) := by
  unfold delegateSlot
  simp only [hc, hv]
  rw [sel_pos ⟨hatt, hh, hch, by rw [hfree]; rfl⟩]

theorem revokeSlot_eq_some (S : CapSys) (actor : PrincipalId) (slot : Nat) (S' : CapSys)
    (h : S.revokeSlot actor slot = some S') :
    ∃ c, S.nodes actor slot = some c ∧ ∀ x s, S'.nodes x s = prune c.id (S.nodes x s) := by
  unfold revokeSlot at h
  cases hn : S.nodes actor slot with
  | none => simp [hn] at h
  | some c =>
    simp only [hn] at h
    cases h
    exact ⟨c, rfl, fun _ _ => rfl⟩

theorem invokeViaSlot_of_nodes (S : CapSys) (actor : PrincipalId) (slot : Nat) (c : CapSlot)
    (t : Target) (bit : Nat) (h : S.nodes actor slot = some c) :
    S.invokeViaSlot actor slot t bit =
      if c.grant.holder = actor ∧ c.grant.permits bit = true ∧ c.grant.scope.covers t = true then
        some c.grant
      else none := by
  unfold invokeViaSlot
  simp only [h]

theorem invokeViaSlot_eq_some (S : CapSys) (actor : PrincipalId) (slot : Nat) (t : Target)
    (bit : Nat) (g : AuthGrant) (h : S.invokeViaSlot actor slot t bit = some g) :
    ∃ c, S.nodes actor slot = some c ∧ c.grant = g ∧ g.holder = actor ∧ g.permits bit = true ∧
      g.scope.covers t = true := by
  cases hn : S.nodes actor slot with
  | none =>
    unfold invokeViaSlot at h
    simp [hn] at h
  | some c =>
    rw [invokeViaSlot_of_nodes S actor slot c t bit hn] at h
    split at h
    · rename_i hcond
      cases h
      exact ⟨c, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2⟩
    · cases h

/-- An object that invokes `b` through a slot holds a capability to `b`. -/
theorem edge_of_invoke (S : CapSys) (actor : PrincipalId) (slot : Nat) (t : Target) (bit : Nat)
    (g : AuthGrant) (h : S.invokeViaSlot actor slot t bit = some g) : S.edge actor g.root := by
  obtain ⟨c, hc, hg, _⟩ := invokeViaSlot_eq_some S actor slot t bit g h
  exact ⟨slot, c, hc, by rw [hg]⟩

end CapSys

/-- A turn on a capability system. -/
inductive CapTurn where
  | mint (actor : PrincipalId) (slot : Nat)
  | delegate (actor : PrincipalId) (capSlot viaSlot : Nat) (child : AuthGrant) (dstSlot : Nat)
  | revoke (actor : PrincipalId) (slot : Nat)
  | drop (actor : PrincipalId) (slot : Nat)

/-- The object that takes the turn. -/
def CapTurn.actor : CapTurn → PrincipalId
  | .mint a _ => a
  | .delegate a _ _ _ _ => a
  | .revoke a _ => a
  | .drop a _ => a

namespace CapSys

/-- Take a turn. A turn that is not allowed changes nothing. -/
def step (S : CapSys) : CapTurn → CapSys
  | .mint a s => (S.mintSlot a s).getD S
  | .delegate a c v g d => (S.delegateSlot a c v g d).getD S
  | .revoke a s => (S.revokeSlot a s).getD S
  | .drop a s => S.dropSlot a s

/-- Take a list of turns. -/
def run (S : CapSys) : List CapTurn → CapSys
  | [] => S
  | t :: ts => run (S.step t) ts

/-- **Only connectivity begets connectivity.** A capability from `x` to `y` present after a turn
was present before it, or `x` is `y` and minted it, or the turn is a `delegate` whose actor held
both a capability to `y` and one to `x`. -/
theorem step_edge (S : CapSys) (t : CapTurn) (x y : PrincipalId) (h : (S.step t).edge x y) :
    S.edge x y ∨ (x = y ∧ ∃ s, t = .mint x s) ∨
      ∃ a cs vs g ds c v, t = .delegate a cs vs g ds ∧ S.nodes a cs = some c ∧
        c.grant.root = y ∧ S.nodes a vs = some v ∧ v.grant.root = x := by
  obtain ⟨s, c', hs, hr⟩ := h
  cases t with
  | mint a sl =>
    have hs' : ((S.mintSlot a sl).getD S).nodes x s = some c' := hs
    cases hm : S.mintSlot a sl with
    | none =>
      rw [hm] at hs'
      exact .inl ⟨s, c', hs', hr⟩
    | some S' =>
      rw [hm] at hs'
      obtain ⟨_, rfl⟩ := mintSlot_eq_some S a sl S' hm
      rcases put_nodes S a sl _ x s c' hs' with ⟨hx, _, hc⟩ | hold
      · subst hx
        subst hc
        exact .inr (.inl ⟨hr, sl, rfl⟩)
      · exact .inl ⟨s, c', hold, hr⟩
  | delegate a cs vs g ds =>
    have hs' : ((S.delegateSlot a cs vs g ds).getD S).nodes x s = some c' := hs
    cases hm : S.delegateSlot a cs vs g ds with
    | none =>
      rw [hm] at hs'
      exact .inl ⟨s, c', hs', hr⟩
    | some S' =>
      rw [hm] at hs'
      obtain ⟨c, v, hc, hv, hatt, _, _, _, rfl⟩ := delegateSlot_eq_some S a cs vs g ds S' hm
      rcases put_nodes S _ ds _ x s c' hs' with ⟨hx, _, hce⟩ | hold
      · refine .inr (.inr ⟨a, cs, vs, g, ds, c, v, rfl, hc, ?_, hv, hx.symm⟩)
        rw [← hr, hce]
        exact hatt.root_eq.symm
      · exact .inl ⟨s, c', hold, hr⟩
  | revoke a sl =>
    have hs' : ((S.revokeSlot a sl).getD S).nodes x s = some c' := hs
    cases hm : S.revokeSlot a sl with
    | none =>
      rw [hm] at hs'
      exact .inl ⟨s, c', hs', hr⟩
    | some S' =>
      rw [hm] at hs'
      obtain ⟨c, _, hall⟩ := revokeSlot_eq_some S a sl S' hm
      have hs'' : S'.nodes x s = some c' := hs'
      rw [hall] at hs''
      exact .inl ⟨s, c', (prune_some _ _ _ hs'').1, hr⟩
  | drop a sl =>
    have hs' : (if x = a ∧ s = sl then none else S.nodes x s) = some c' := hs
    by_cases hc : x = a ∧ s = sl
    · rw [sel_pos hc] at hs'
      cases hs'
    · rw [sel_neg hc] at hs'
      exact .inl ⟨s, c', hs', hr⟩

end CapSys

/-! ## Confinement -/

/-- The turn hands a capability to a member of `G`, in state `S`. -/
def CapTurn.delegatesInto (S : CapSys) (G : PrincipalId → Prop) : CapTurn → Prop
  | .delegate a _ v _ _ => ∃ c, S.nodes a v = some c ∧ G c.grant.root
  | _ => False

namespace CapSys

/-- Every turn of the run that delegates into `G` is taken by a member of `G`. -/
def Confined (G : PrincipalId → Prop) : CapSys → List CapTurn → Prop
  | _, [] => True
  | S, t :: ts => (G t.actor ∨ ¬ t.delegatesInto S G) ∧ Confined G (S.step t) ts

theorem step_confined (G : PrincipalId → Prop) (target : PrincipalId) (htgt : ¬ G target)
    (S : CapSys) (t : CapTurn) (h0 : ∀ a, G a → ¬ S.edge a target)
    (hc : G t.actor ∨ ¬ t.delegatesInto S G) : ∀ a, G a → ¬ (S.step t).edge a target := by
  intro a ha he
  rcases step_edge S t a target he with h | ⟨e, _⟩ | ⟨act, cs, vs, g, ds, c, v, rfl, hcn, hcr, hvn, hvr⟩
  · exact h0 a ha h
  · exact htgt (e ▸ ha)
  · rcases hc with hact | hno
    · exact h0 act hact ⟨cs, c, hcn, hcr⟩
    · exact hno ⟨v, hvn, by rw [hvr]; exact ha⟩

/-- **Capability confinement.** Let no member of `G` hold a capability to `target`, an object
outside `G`. Whatever turns are taken, by members of `G` and by others, so long as no object
outside `G` delegates into `G`, no member of `G` ever holds a capability to `target`. -/
theorem only_connectivity_begets_connectivity (G : PrincipalId → Prop) (target : PrincipalId)
    (htgt : ¬ G target) : ∀ (turns : List CapTurn) (S : CapSys),
    (∀ a, G a → ¬ S.edge a target) → Confined G S turns →
    ∀ a, G a → ¬ (S.run turns).edge a target
  | [], _, h0, _ => h0
  | t :: ts, S, h0, hc =>
    only_connectivity_begets_connectivity G target htgt ts (S.step t)
      (step_confined G target htgt S t h0 hc.1) hc.2

/-- A confined object invokes `target` through no slot, on no operation. -/
theorem confined_cannot_invoke (G : PrincipalId → Prop) (target : PrincipalId) (htgt : ¬ G target)
    (turns : List CapTurn) (S : CapSys) (h0 : ∀ a, G a → ¬ S.edge a target)
    (hc : Confined G S turns) (a : PrincipalId) (ha : G a) (slot : Nat) (t : Target) (bit : Nat)
    (g : AuthGrant) (hinv : (S.run turns).invokeViaSlot a slot t bit = some g) :
    g.root ≠ target := fun e =>
  only_connectivity_begets_connectivity G target htgt turns S h0 hc a ha
    (e ▸ edge_of_invoke _ a slot t bit g hinv)

/-- No capability crosses the boundary of `G`, in either direction. -/
def Closed (G : PrincipalId → Prop) (S : CapSys) : Prop :=
  ∀ a b, S.edge a b → (G a ↔ G b)

theorem step_closed (G : PrincipalId → Prop) (S : CapSys) (t : CapTurn) (h : Closed G S) :
    Closed G (S.step t) := by
  intro x y he
  rcases step_edge S t x y he with h' | ⟨e, _⟩ | ⟨act, cs, vs, g, ds, c, v, _, hcn, hcr, hvn, hvr⟩
  · exact h x y h'
  · rw [e]
  · exact (h act x ⟨vs, v, hvn, hvr⟩).symm.trans (h act y ⟨cs, c, hcn, hcr⟩)

/-- **An isolated component stays isolated.** If no capability crosses the boundary of `G`, none
does after any turns, taken by anyone. -/
theorem isolated_component_never_connects (G : PrincipalId → Prop) :
    ∀ (turns : List CapTurn) (S : CapSys), Closed G S → Closed G (S.run turns)
  | [], _, h => h
  | t :: ts, S, h => isolated_component_never_connects G ts (S.step t) (step_closed G S t h)

/-- An object with no path to `target` in the capability graph never holds a capability to
it. -/
theorem isolated_never_holds (G : PrincipalId → Prop) (S : CapSys) (hcl : Closed G S)
    (a target : PrincipalId) (ha : G a) (htgt : ¬ G target) (turns : List CapTurn) :
    ¬ (S.run turns).edge a target := fun he =>
  htgt ((isolated_component_never_connects G turns S hcl a target he).mp ha)

/-! ## Introduction -/

/-- **Three-party introduction.** Alice holds `cB`, a capability to Bob, in `sB` and a
capability to Carol in `sC`; `child` attenuates `cB` and names Carol as holder; Carol's `dslot`
is empty. After Alice's `delegate`:

* Carol's `dslot` holds `child`, derived from `cB`, and `child` is rooted at Bob;
* Carol invokes through `dslot` exactly the operations `child` permits on the targets it covers;
* everything she invokes through it, `cB` permits and covers, within `cB`'s slice;
* no other slot of any node has changed, so Bob holds what he held;
* a Carol who held no capability to Bob invoked him through no slot before the turn, and a Bob
  who held none to Carol holds none after it. -/
theorem three_party_introduction_sound (S : CapSys) (A B C : PrincipalId) (sB sC dslot : Nat)
    (cB cC : CapSlot) (child : AuthGrant) (hB : S.nodes A sB = some cB)
    (hBroot : cB.grant.root = B) (hBh : cB.grant.holder = A) (hC : S.nodes A sC = some cC)
    (hCroot : cC.grant.root = C) (hatt : Attenuates child cB.grant) (hholder : child.holder = C)
    (hfree : S.nodes C dslot = none) :
    (S.step (.delegate A sB sC child dslot)).nodes C dslot =
        some ⟨S.next, cB.id :: cB.ancestors, child⟩ ∧
      child.root = B ∧
      (∀ t bit, (S.step (.delegate A sB sC child dslot)).invokeViaSlot C dslot t bit = some child ↔
        (child.permits bit = true ∧ child.scope.covers t = true)) ∧
      (∀ t bit g, (S.step (.delegate A sB sC child dslot)).invokeViaSlot C dslot t bit = some g →
        g = child ∧ cB.grant.permits bit = true ∧ cB.grant.scope.covers t = true ∧
          cB.grant.sliceLo ≤ g.sliceLo ∧ g.sliceHi ≤ cB.grant.sliceHi) ∧
      (∀ x s, ¬ (x = C ∧ s = dslot) →
        (S.step (.delegate A sB sC child dslot)).nodes x s = S.nodes x s) ∧
      (¬ S.edge C B → ∀ slot t bit g, S.invokeViaSlot C slot t bit = some g → g.root ≠ B) ∧
      (B ≠ C → ¬ S.edge B C → ¬ (S.step (.delegate A sB sC child dslot)).edge B C) := by
  subst hBroot
  subst hCroot
  have hstep : S.step (.delegate A sB sC child dslot) =
      S.put cC.grant.root dslot ⟨S.next, cB.id :: cB.ancestors, child⟩ := by
    show (S.delegateSlot A sB sC child dslot).getD S = _
    rw [delegateSlot_some S A sB sC child dslot cB cC hB hC hatt hBh hholder hfree]
    rfl
  have hinv : ∀ t bit, (S.step (.delegate A sB sC child dslot)).invokeViaSlot cC.grant.root dslot
      t bit = if child.holder = cC.grant.root ∧ child.permits bit = true ∧
        child.scope.covers t = true then some child else none := by
    intro t bit
    rw [hstep]
    exact invokeViaSlot_of_nodes _ _ _ _ t bit (put_self S _ _ _)
  refine ⟨by rw [hstep]; exact put_self S _ _ _, hatt.root_eq, fun t bit => ?_, fun t bit g h => ?_,
    fun x s hne => by rw [hstep]; exact put_other S _ _ _ x s hne,
    fun hne slot t bit g h e => hne (e ▸ edge_of_invoke S _ slot t bit g h), fun hBC hne he => ?_⟩
  · rw [hinv]
    constructor
    · intro h
      split at h
      · rename_i hc
        exact hc.2
      · cases h
    · intro h
      rw [sel_pos ⟨hholder, h.1, h.2⟩]
  · rw [hinv] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨rfl, hatt.permits bit hc.2.1, hatt.covers t hc.2.2, hatt.slice_lo, hatt.slice_hi⟩
    · cases h
  · obtain ⟨s, c', hs, hr⟩ := he
    rw [hstep] at hs
    rcases put_nodes S _ dslot _ _ s c' hs with ⟨hx, _, _⟩ | hold
    · exact hBC hx
    · exact hne ⟨s, c', hold, hr⟩

/-- **A revocation reaches every derivation.** After `actor` revokes the capability in its
`slot`, a slot that still holds a capability held it before, and that capability does not derive
from the revoked one. -/
theorem revoke_kills_descendants (S : CapSys) (actor : PrincipalId) (slot : Nat) (c : CapSlot)
    (h : S.nodes actor slot = some c) (x : PrincipalId) (s : Nat) (c' : CapSlot)
    (h' : (S.step (.revoke actor slot)).nodes x s = some c') :
    S.nodes x s = some c' ∧ c.id ∉ c'.ancestors := by
  have hrev : S.revokeSlot actor slot =
      some { nodes := fun a s => prune c.id (S.nodes a s), next := S.next } := by
    unfold revokeSlot
    simp only [h]
  have hs : ((S.revokeSlot actor slot).getD S).nodes x s = some c' := h'
  rw [hrev] at hs
  exact prune_some c.id (S.nodes x s) c' hs

/-- **Alice revokes the introduction.** In the setting of `three_party_introduction_sound`,
after Alice revokes her capability to Bob, Carol's slot is empty and she invokes nothing through
it. -/
theorem introduction_revoked (S : CapSys) (A C : PrincipalId) (sB sC dslot : Nat)
    (cB cC : CapSlot) (child : AuthGrant) (hB : S.nodes A sB = some cB)
    (hBh : cB.grant.holder = A) (hC : S.nodes A sC = some cC) (hCroot : cC.grant.root = C)
    (hatt : Attenuates child cB.grant) (hholder : child.holder = C)
    (hfree : S.nodes C dslot = none) :
    (((S.step (.delegate A sB sC child dslot)).step (.revoke A sB)).nodes C dslot = none) ∧
      ∀ t bit, ((S.step (.delegate A sB sC child dslot)).step (.revoke A sB)).invokeViaSlot C
        dslot t bit = none := by
  obtain ⟨hnew, _, _, _, hframe, _, _⟩ := three_party_introduction_sound S A cB.grant.root C sB sC
    dslot cB cC child hB rfl hBh hC hCroot hatt hholder hfree
  have hA : (S.step (.delegate A sB sC child dslot)).nodes A sB = some cB := by
    rw [hframe A sB fun hc => by
      rw [hc.1, hc.2, hfree] at hB
      cases hB]
    exact hB
  have hnone : ((S.step (.delegate A sB sC child dslot)).step (.revoke A sB)).nodes C dslot =
      none := by
    cases hn : ((S.step (.delegate A sB sC child dslot)).step (.revoke A sB)).nodes C dslot with
    | none => rfl
    | some c' =>
      obtain ⟨hold, hnot⟩ := revoke_kills_descendants _ A sB cB hA C dslot c' hn
      rw [hnew] at hold
      cases hold
      exact absurd List.mem_cons_self hnot
  refine ⟨hnone, fun t bit => ?_⟩
  unfold invokeViaSlot
  simp only [hnone]

/-! ## Every slot's slice fits a word

`slotCtx` builds a call context only from a grant whose slice ends below `2^64`
(`AuthCtx.no_wrap`). That is a property of the capability system, not of one call: `mint` puts
the actor's own grant, whose slice ends at `2^64 - 1`, and `delegate` puts an attenuation, whose
slice lies inside its parent's. So a system whose initial slots fit keeps them fitting through any
turns (`run_slicesFit`), and every grant a slot invocation returns can make a context
(`invokeViaSlot_sliceHi_lt`). `panzk_zkvm::bushel_host::CapTable::genesis` and the host
snapshot decoder refuse a grant whose slice does not fit; turns cannot make one. -/

/-- Every grant in every slot has a slice that ends within a word. -/
def SlicesFit (S : CapSys) : Prop :=
  ∀ a s c, S.nodes a s = some c → c.grant.sliceHi < 2 ^ 64

theorem self_sliceHi_lt (p : PrincipalId) : (AuthGrant.self p).sliceHi < 2 ^ 64 := by
  show (0#64).toNat + (18446744073709551615#64).toNat < 2 ^ 64
  decide

/-- **A turn keeps every slot's slice within a word.** -/
theorem step_slicesFit (S : CapSys) (t : CapTurn) (h : SlicesFit S) : SlicesFit (S.step t) := by
  intro x s c' hs
  cases t with
  | mint a sl =>
    have hs' : ((S.mintSlot a sl).getD S).nodes x s = some c' := hs
    cases hm : S.mintSlot a sl with
    | none =>
      rw [hm] at hs'
      exact h x s c' hs'
    | some S' =>
      rw [hm] at hs'
      obtain ⟨_, rfl⟩ := mintSlot_eq_some S a sl S' hm
      rcases put_nodes S a sl _ x s c' hs' with ⟨_, _, hc⟩ | hold
      · subst hc
        exact self_sliceHi_lt a
      · exact h x s c' hold
  | delegate a cs vs g ds =>
    have hs' : ((S.delegateSlot a cs vs g ds).getD S).nodes x s = some c' := hs
    cases hm : S.delegateSlot a cs vs g ds with
    | none =>
      rw [hm] at hs'
      exact h x s c' hs'
    | some S' =>
      rw [hm] at hs'
      obtain ⟨c, v, hc, _, hatt, _, _, _, rfl⟩ := delegateSlot_eq_some S a cs vs g ds S' hm
      rcases put_nodes S _ ds _ x s c' hs' with ⟨_, _, hce⟩ | hold
      · subst hce
        exact Nat.lt_of_le_of_lt hatt.slice_hi (h a cs c hc)
      · exact h x s c' hold
  | revoke a sl =>
    have hs' : ((S.revokeSlot a sl).getD S).nodes x s = some c' := hs
    cases hm : S.revokeSlot a sl with
    | none =>
      rw [hm] at hs'
      exact h x s c' hs'
    | some S' =>
      rw [hm] at hs'
      obtain ⟨c, _, hall⟩ := revokeSlot_eq_some S a sl S' hm
      have hs'' : S'.nodes x s = some c' := hs'
      rw [hall] at hs''
      exact h x s c' (prune_some _ _ _ hs'').1
  | drop a sl =>
    have hs' : (if x = a ∧ s = sl then none else S.nodes x s) = some c' := hs
    by_cases hc : x = a ∧ s = sl
    · rw [sel_pos hc] at hs'
      cases hs'
    · rw [sel_neg hc] at hs'
      exact h x s c' hs'

/-- **Any run keeps every slot's slice within a word.** -/
theorem run_slicesFit : ∀ (turns : List CapTurn) (S : CapSys), SlicesFit S →
    SlicesFit (S.run turns)
  | [], _, h => h
  | t :: ts, S, h => run_slicesFit ts (S.step t) (step_slicesFit S t h)

/-- The grant a slot invocation returns, in a system whose slots fit, discharges `slotCtx`'s
`hnw`. -/
theorem invokeViaSlot_sliceHi_lt (S : CapSys) (hfit : SlicesFit S) (actor : PrincipalId)
    (slot : Nat) (t : Target) (bit : Nat) (g : AuthGrant)
    (h : S.invokeViaSlot actor slot t bit = some g) : g.sliceHi < 2 ^ 64 := by
  obtain ⟨c, hc, hg, _⟩ := invokeViaSlot_eq_some S actor slot t bit g h
  rw [← hg]
  exact hfit actor slot c hc

/-- Endow the slots in order, as in `CapTable::genesis`. The node has depth 16 with
four leaves per slot. The word addition must not carry out of bit 63. -/
def endow (S : CapSys) : List (PrincipalId × UInt32 × AuthGrant) → Option CapSys
  | [] => some S
  | (a, slot, g) :: rest =>
    if g.holder = a ∧ slot.toNat < 2 ^ 14 ∧ (S.nodes a slot.toNat).isNone = true ∧
        g.offset.toNat ≤ (g.offset + g.cap).toNat then
      endow (S.put a slot.toNat ⟨S.next, [], g⟩) rest
    else none

def genesis (es : List (PrincipalId × UInt32 × AuthGrant)) : Option CapSys :=
  endow ⟨fun _ _ => none, 0⟩ es

theorem genesis_slicesFit {es : List (PrincipalId × UInt32 × AuthGrant)} {S : CapSys}
    (ok : genesis es = some S) : SlicesFit S := by
  suffices aux : ∀ (xs : List (PrincipalId × UInt32 × AuthGrant)) (A : CapSys),
      SlicesFit A → endow A xs = some S → SlicesFit S from
    aux es ⟨fun _ _ => none, 0⟩ (fun _ _ _ h => nomatch h) ok
  intro xs
  induction xs with
  | nil => intro A fit h; cases h; exact fit
  | cons x xs ih =>
    obtain ⟨a, slot, g⟩ := x
    intro A fit h
    rw [endow] at h
    split at h
    · rename_i passed
      refine ih _ (fun b j c hc => ?_) h
      rcases put_nodes _ _ _ _ _ _ _ hc with ⟨_, _, rfl⟩ | old
      · have lo := passed.2.2.2
        rw [BitVec.toNat_add] at lo
        have := g.offset.isLt
        have := g.cap.isLt
        show g.offset.toNat + g.cap.toNat < 2 ^ 64
        omega
      · exact fit b j c old
    · cases h

/-- A returned grant can supply the no-wrap field of `slotCtx` after any number of turns. -/
theorem endowed_invoke_sliceHi_lt {es : List (PrincipalId × UInt32 × AuthGrant)} {S : CapSys}
    (ok : genesis es = some S) (turns : List CapTurn) (actor : PrincipalId) (slot : Nat)
    (t : Target) (bit : Nat) (g : AuthGrant) (h : (S.run turns).invokeViaSlot actor slot t bit = some g) :
    g.sliceHi < 2 ^ 64 :=
  invokeViaSlot_sliceHi_lt _ (run_slicesFit turns S (genesis_slicesFit ok)) actor slot t bit g h

/-- Check the finite endowments instead of quantifying over a function
from principals and unbounded slot numbers. -/
def internalGrants (member : PrincipalId → Bool) (es : List (PrincipalId × UInt32 × AuthGrant)) : Bool :=
  es.all fun e => member e.1 == member e.2.2.root

theorem genesis_closed (member : PrincipalId → Bool) {es : List (PrincipalId × UInt32 × AuthGrant)}
    {S : CapSys} (ok : genesis es = some S) (inside : internalGrants member es = true) :
    Closed (fun a => member a = true) S := by
  let G := fun a => member a = true
  suffices aux : ∀ (xs : List (PrincipalId × UInt32 × AuthGrant)) (A : CapSys),
      Closed G A → internalGrants member xs = true → endow A xs = some S → Closed G S from
    aux es ⟨fun _ _ => none, 0⟩ (fun _ _ ⟨_, _, h, _⟩ => nomatch h) inside ok
  intro xs
  induction xs with
  | nil => intro A closed _ h; cases h; exact closed
  | cons x xs ih =>
    obtain ⟨a, slot, g⟩ := x
    intro A closed check h
    simp only [internalGrants, List.all_cons, Bool.and_eq_true, beq_iff_eq] at check
    rw [endow] at h
    split at h
    · refine ih _ ?_ check.2 h
      rintro b c ⟨i, v, hv, root⟩
      rcases put_nodes _ _ _ _ _ _ _ hv with ⟨rfl, _, rfl⟩ | old
      · subst c
        change member _ = true ↔ member g.root = true
        rw [check.1]
      · exact closed b c ⟨i, v, old, root⟩
    · cases h

/-- Even a refused delegation into the component needs a via slot to
one of its members. The edge therefore identifies the actor as a member. -/
theorem confined_of_closed {G : PrincipalId → Prop} {S : CapSys} (closed : Closed G S)
    (turns : List CapTurn) : Confined G S turns := by
  induction turns generalizing S with
  | nil => trivial
  | cons t ts ih =>
    refine ⟨?_, ih (step_closed G S t closed)⟩
    cases t with
    | delegate a cs vs child ds =>
      by_cases ha : G a
      · exact .inl ha
      · exact .inr fun ⟨v, hv, mem⟩ => ha ((closed a _ ⟨vs, v, hv, rfl⟩).mpr mem)
    | _ => exact .inr id

theorem internal_invoke (member : PrincipalId → Bool) {es : List (PrincipalId × UInt32 × AuthGrant)}
    {S : CapSys} (ok : genesis es = some S) (inside : internalGrants member es = true)
    (turns : List CapTurn) {a : PrincipalId} (ha : member a = true) {slot : Nat}
    {t : Target} {bit : Nat} {g : AuthGrant} (call : (S.run turns).invokeViaSlot a slot t bit = some g) :
    member g.root = true := by
  have closed := genesis_closed member ok inside
  apply Decidable.byContradiction
  intro outside
  have initial : ∀ x, member x = true → ¬ S.edge x g.root :=
    fun x hx edge => outside ((closed x _ edge).mp hx)
  exact confined_cannot_invoke _ _ outside turns S initial (confined_of_closed closed turns) a ha slot t bit g call rfl

/-! ## Slots and call contexts -/

/-- The call context of an object that presents the grant of one of its slots. -/
def slotCtx (g : AuthGrant) (actor : PrincipalId) (t : Target) (era : BitVec 64)
    (ds : List DischargeToken) (hh : g.holder = actor) (hlive : era.toNat ≤ g.expiryEra.toNat)
    (hnw : g.sliceHi < 2 ^ 64) (hds : ∀ d ∈ ds, era.toNat ≤ d.expiryEra.toNat) : AuthCtx where
  caller := actor
  grant := g
  target := t
  verifiedEra := era
  amplifier := none
  discharges := ds
  holder_eq := hh
  live := hlive
  no_wrap := hnw
  companion_ok := fun _ h => by cases h
  discharges_live := hds

/-- **A slot invocation acts for the root of its grant.** When `invokeViaSlot` accepts and the
grant's caveats are discharged on `t`, the call context built from the slot acts, on that
operation of that target, for the object the capability points to. -/
theorem slot_invocation_acts_for_root (S : CapSys) (actor : PrincipalId) (slot : Nat)
    (t : Target) (bit : Nat) (g : AuthGrant) (era : BitVec 64) (ds : List DischargeToken)
    (hinv : S.invokeViaSlot actor slot t bit = some g) (hdis : g.discharged actor t ds none = true)
    (hh : g.holder = actor) (hlive : era.toNat ≤ g.expiryEra.toNat) (hnw : g.sliceHi < 2 ^ 64)
    (hds : ∀ d ∈ ds, era.toNat ≤ d.expiryEra.toNat) :
    (slotCtx g actor t era ds hh hlive hnw hds).actsForOn t bit = g.root := by
  obtain ⟨_, _, _, _, hp, hcov⟩ := invokeViaSlot_eq_some S actor slot t bit g hinv
  have hd : (slotCtx g actor t era ds hh hlive hnw hds).direct t bit = true := by
    show (g.scope.covers t && g.discharged actor t ds none && g.permits bit) = true
    rw [hcov, hdis, hp]
    rfl
  unfold AuthCtx.actsForOn
  rw [hd]
  rfl

/-- **No capability, no authority.** An object that holds no capability to `b` and is not `b`
acts for `b` on no operation, whichever of its slots the context's grant comes from. -/
theorem no_edge_no_authority (S : CapSys) (a b : PrincipalId) (hne : ¬ S.edge a b) (hab : a ≠ b)
    (c : AuthCtx) (hcaller : c.caller = a) (hslot : ∃ s cs, S.nodes a s = some cs ∧ cs.grant = c.grant)
    (bit : Nat) : c.actsFor bit ≠ b := by
  obtain ⟨s, cs, hs, hg⟩ := hslot
  exact c.actsFor_ne bit b (by rw [hcaller]; exact hab) fun hr => hne ⟨s, cs, hs, by rw [hg]; exact hr⟩

/-! ## Journaled capability turns -/

/-- Execute one capability turn, returning `none` when refused (`drop` refuses an empty slot). -/
def stepOption (S : CapSys) : CapTurn → Option CapSys
  | .mint a s => S.mintSlot a s
  | .delegate a c v g d => S.delegateSlot a c v g d
  | .revoke a s => S.revokeSlot a s
  | .drop a s =>
    match S.nodes a s with
    | some _ => some (S.dropSlot a s)
    | none => none

theorem stepOption_getD_eq_step (S : CapSys) (t : CapTurn) :
    (S.stepOption t).getD S = S.step t := by
  cases t with
  | mint _ _ => rfl
  | delegate _ _ _ _ _ => rfl
  | revoke _ _ => rfl
  | drop a s =>
    simp only [stepOption, step]
    cases hn : S.nodes a s with
    | some _ => rfl
    | none =>
      show S = S.dropSlot a s
      cases S with
      | mk nodes next =>
        simp only [dropSlot, mk.injEq, and_true]
        funext x s'
        by_cases hc : x = a ∧ s' = s
        · rw [sel_pos hc, hc.1, hc.2]
          exact hn
        · rw [sel_neg hc]

/-- A journaled capability turn: the accepted turn together with the pre- and post-commitments. -/
structure CapLogEntry (D : Type) where
  turn : CapTurn
  preCommit : D
  postCommit : D

/-- Step `S` with `t`, returning the updated system and a journal entry iff the turn succeeded. -/
def stepLogged {D : Type} (commit : CapSys → D) (S : CapSys) (t : CapTurn) :
    CapSys × Option (CapLogEntry D) :=
  match S.stepOption t with
  | some S' => (S', some ⟨t, commit S, commit S'⟩)
  | none => (S, none)

/-- Run a sequence of turns, collecting one `CapLogEntry` for every accepted turn in order. -/
def runLogged {D : Type} (commit : CapSys → D) (S : CapSys) :
    List CapTurn → CapSys × List (CapLogEntry D)
  | [] => (S, [])
  | t :: ts =>
    match S.stepLogged commit t with
    | (S1, some e) =>
      let (S2, rest) := S1.runLogged commit ts
      (S2, e :: rest)
    | (S1, none) => S1.runLogged commit ts

theorem stepLogged_fst {D : Type} (commit : CapSys → D) (S : CapSys) (t : CapTurn) :
    (S.stepLogged commit t).1 = S.step t := by
  unfold stepLogged
  rw [← stepOption_getD_eq_step S t]
  cases S.stepOption t <;> rfl

/-- **Journaled execution matches `CapSys.run`.** Recording accepted turns into the audit log
never alters the capability state. -/
theorem runLogged_sys_eq {D : Type} (commit : CapSys → D) :
    ∀ (turns : List CapTurn) (S : CapSys), (S.runLogged commit turns).1 = S.run turns
  | [], _ => rfl
  | t :: ts, S => by
    unfold runLogged run
    have h1 := stepLogged_fst commit S t
    cases hst : S.stepLogged commit t with
    | mk S1 opt =>
      rw [hst] at h1
      cases opt with
      | none =>
        show (S1.runLogged commit ts).1 = (S.step t).run ts
        rw [← h1]
        exact runLogged_sys_eq commit ts S1
      | some e =>
        show (S1.runLogged commit ts).1 = (S.step t).run ts
        rw [← h1]
        exact runLogged_sys_eq commit ts S1

/-- A contiguous chain of capability log entries from commitment `start` to `finish`. -/
def CapLogChain {D : Type} : D → D → List (CapLogEntry D) → Prop
  | start, finish, [] => start = finish
  | start, finish, e :: rest => e.preCommit = start ∧ CapLogChain e.postCommit finish rest

/-- **Every journaled run produces a contiguous commitment chain** from `commit S` to
`commit (S.run turns)`. -/
theorem runLogged_chain_contiguous {D : Type} (commit : CapSys → D) :
    ∀ (turns : List CapTurn) (S : CapSys),
      CapLogChain (commit S) (commit (S.runLogged commit turns).1) (S.runLogged commit turns).2
  | [], _ => rfl
  | t :: ts, S => by
    unfold runLogged
    cases hst : S.stepLogged commit t with
    | mk S1 opt =>
      cases opt with
      | none =>
        unfold stepLogged at hst
        cases hopt : S.stepOption t with
        | none =>
          rw [hopt] at hst
          cases hst
          exact runLogged_chain_contiguous commit ts S
        | some S' =>
          rw [hopt] at hst
          cases hst
      | some e =>
        unfold stepLogged at hst
        cases hopt : S.stepOption t with
        | none =>
          rw [hopt] at hst
          cases hst
        | some S' =>
          rw [hopt] at hst
          cases hst
          exact ⟨rfl, runLogged_chain_contiguous commit ts S1⟩

/-- Hash-chained head of a capability audit log (`BushelHost::verify_log`). -/
def capLogHead {D : Type} (chain : D → CapLogEntry D → D) (init : D) :
    List (CapLogEntry D) → D
  | [] => init
  | e :: rest => capLogHead chain (chain init e) rest

/-- The `(accumulator, entry)` pairs compressed while computing `capLogHead chain init l`. -/
def capLogInputs {D : Type} (chain : D → CapLogEntry D → D) (init : D) :
    List (CapLogEntry D) → List (D × CapLogEntry D)
  | [] => []
  | e :: rest => (init, e) :: capLogInputs chain (chain init e) rest

/-- Hash-chained capability log binding: two distinct same-length logs with the same
hash-chain head exhibit a collision among the `(accumulator, entry)` pairs compressed for them. -/
theorem capLogHead_binding {D : Type} (chain : D → CapLogEntry D → D) :
    ∀ (l₁ l₂ : List (CapLogEntry D)) (h₁ h₂ : D),
      l₁.length = l₂.length →
      capLogHead chain h₁ l₁ = capLogHead chain h₂ l₂ →
      (h₁ = h₂ ∧ l₁ = l₂) ∨
        Dsig.CollisionIn (fun p => chain p.1 p.2)
          (capLogInputs chain h₁ l₁ ++ capLogInputs chain h₂ l₂)
  | [], [], h₁, h₂, _, heq => .inl ⟨heq, rfl⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | e₁ :: r₁, e₂ :: r₂, h₁, h₂, hlen, heq => by
    have hlen' : r₁.length = r₂.length := by simpa using hlen
    rcases capLogHead_binding chain r₁ r₂ (chain h₁ e₁) (chain h₂ e₂) hlen' heq with
      ⟨hch, htail⟩ | hcol
    · by_cases hp : (h₁, e₁) = (h₂, e₂)
      · obtain ⟨hh, he⟩ := Prod.mk.inj hp
        exact .inl ⟨hh, by rw [he, htail]⟩
      · exact .inr ⟨(h₁, e₁), List.mem_append_left _ List.mem_cons_self,
          (h₂, e₂), List.mem_append_right _ List.mem_cons_self, hp, hch⟩
    · exact .inr (hcol.mono fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))

end CapSys

#assert_std_axioms CapSys.step_edge
#assert_std_axioms CapSys.only_connectivity_begets_connectivity
#assert_std_axioms CapSys.isolated_component_never_connects
#assert_std_axioms CapSys.three_party_introduction_sound
#assert_std_axioms CapSys.introduction_revoked
#assert_std_axioms CapSys.runLogged_sys_eq
#assert_std_axioms CapSys.runLogged_chain_contiguous
#assert_std_axioms CapSys.capLogHead_binding
#assert_std_axioms CapSys.run_slicesFit
#assert_std_axioms CapSys.invokeViaSlot_sliceHi_lt

end PanZk.Bushel
