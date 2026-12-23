-- SPDX-License-Identifier: AGPL-3.0-or-later

/-!
# A collision among named inputs

A binding theorem for a hash `H` concludes "the two openings agree, or `H` collides". When `H` maps a
larger type into a smaller one, two distinct inputs with one image exist by counting, so the bare
alternative `∃ x y, x ≠ y ∧ H x = H y` is true whatever the theorem's first alternative says.
`CollisionIn H qs` is the alternative a statement can use: the two colliding inputs are among `qs`,
the inputs that the objects in the statement hashed. Its truth is decided by evaluating `H` on a
finite list the statement names.

A hash of two arguments is used uncurried, `CollisionIn (fun p => node p.1 p.2) qs`.
-/

namespace Dsig

universe u v

/-- Two different inputs among `qs` with one image under `H`. -/
def CollisionIn {α : Type u} {β : Type v} (H : α → β) (qs : List α) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs, x ≠ y ∧ H x = H y

namespace CollisionIn

variable {α : Type u} {β : Type v} {H : α → β} {qs rs : List α}

theorem intro {x y : α} (hx : x ∈ qs) (hy : y ∈ qs) (ne : x ≠ y) (eq : H x = H y) : CollisionIn H qs :=
  ⟨x, hx, y, hy, ne, eq⟩

/-- A collision among `qs` is one among any list that holds `qs`. -/
theorem mono (h : CollisionIn H qs) (s : ∀ x ∈ qs, x ∈ rs) : CollisionIn H rs :=
  let ⟨x, hx, y, hy, r⟩ := h
  ⟨x, s x hx, y, s y hy, r⟩

theorem subset (h : CollisionIn H qs) (s : qs ⊆ rs) : CollisionIn H rs := h.mono fun _ hx => s hx

theorem append_left (h : CollisionIn H qs) (rs : List α) : CollisionIn H (qs ++ rs) :=
  h.mono fun _ hx => List.mem_append_left _ hx

theorem append_right (qs : List α) (h : CollisionIn H rs) : CollisionIn H (qs ++ rs) :=
  h.mono fun _ hx => List.mem_append_right _ hx

theorem cons (a : α) (h : CollisionIn H qs) : CollisionIn H (a :: qs) :=
  h.mono fun _ hx => List.mem_cons_of_mem _ hx

/-- A collision among the images of `qs` under an injective packing `f` is one among `qs`. -/
theorem of_map {γ : Type u} {f : γ → α} {ps : List γ} (h : CollisionIn H (ps.map f)) :
    CollisionIn (fun c => H (f c)) ps := by
  obtain ⟨x, hx, y, hy, ne, eq⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  exact ⟨a, ha, b, hb, fun e => ne (e ▸ rfl), eq⟩

/-- No list of fewer than two inputs holds a collision. -/
theorem not_nil : ¬ CollisionIn H ([] : List α) := fun ⟨_, hx, _⟩ => nomatch hx

theorem not_singleton (a : α) : ¬ CollisionIn H [a] := fun ⟨_, hx, _, hy, ne, _⟩ =>
  ne ((List.mem_singleton.1 hx).trans (List.mem_singleton.1 hy).symm)

end CollisionIn

/-- Two inputs among `qs` with one image are the same input, or collide among `qs`. -/
theorem eq_or_collisionIn {α : Type u} {β : Type v} {H : α → β} {qs : List α} {x y : α}
    (hx : x ∈ qs) (hy : y ∈ qs) (h : H x = H y) : x = y ∨ CollisionIn H qs :=
  Classical.byCases (fun e : x = y => .inl e) fun ne => .inr ⟨x, hx, y, hy, ne, h⟩

/-- The same for the two inputs at hand. -/
theorem eq_or_collisionIn_pair {α : Type u} {β : Type v} {H : α → β} {x y : α} (h : H x = H y) :
    x = y ∨ CollisionIn H [x, y] :=
  eq_or_collisionIn (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

end Dsig
