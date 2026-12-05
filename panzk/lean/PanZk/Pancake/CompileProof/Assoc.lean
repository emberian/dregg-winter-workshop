import PanZk.Pancake.Compile

/-! Facts about the association lists that stand in for HOL finite maps, and about the shape,
size and flattening of panLang values. -/

namespace PanZk.Pancake

section Assoc
variable {α β : Type} [BEq α] [LawfulBEq α]

theorem lookup_insert (k j : α) (v : β) (l : List (α × β)) :
    lookup j (insert k v l) = if j == k then some v else lookup j l := by
  induction l with
  | nil => simp [insert, lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      by_cases hj : j = k <;> simp [insert, lookup, hj]
    · have hb : (k == k') = false := by simpa using hk
      by_cases hj : j = k'
      · subst hj
        have : (j == k) = false := by simpa using fun h => hk h.symm
        simp [insert, lookup, hb, this]
      · have hb' : (j == k') = false := by simpa using hj
        simp [insert, lookup, hb, hb', ih]

theorem lookup_insert_self (k : α) (v : β) (l : List (α × β)) :
    lookup k (insert k v l) = some v := by
  simp [lookup_insert]

theorem lookup_insert_ne {k j : α} (h : j ≠ k) (v : β) (l : List (α × β)) :
    lookup j (insert k v l) = lookup j l := by
  have : (j == k) = false := by simpa using h
  simp [lookup_insert, this]

theorem lookup_erase_ne {k j : α} (h : j ≠ k) (l : List (α × β)) :
    lookup j (erase k l) = lookup j l := by
  induction l with
  | nil => simp [erase]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      have : (j == k) = false := by simpa using h
      simp [erase, lookup, this]
    · have hb : (k == k') = false := by simpa using hk
      simp [erase, lookup, hb, ih]

theorem lookup_eq_none_of_not_mem {k : α} {l : List (α × β)} (h : k ∉ l.map Prod.fst) :
    lookup k l = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (k == k') = false := by simpa using h.1
    simp [lookup, hb, ih h.2]

theorem mem_keys_of_lookup {k : α} {v : β} {l : List (α × β)} (h : lookup k l = some v) :
    k ∈ l.map Prod.fst := by
  apply Classical.byContradiction
  intro hn
  rw [lookup_eq_none_of_not_mem hn] at h
  cases h

/-- The keys of an association list are pairwise distinct, as they are in a finite map. -/
def KeysDistinct (l : List (α × β)) : Prop := (l.map Prod.fst).Nodup

omit [BEq α] [LawfulBEq α] in
theorem keysDistinct_nil : KeysDistinct ([] : List (α × β)) := by simp [KeysDistinct]

theorem insert_cons_self (k : α) (v v' : β) (tl : List (α × β)) :
    insert k v ((k, v') :: tl) = (k, v) :: tl := by simp [insert]

theorem insert_cons_ne {k k' : α} (h : k ≠ k') (v v' : β) (tl : List (α × β)) :
    insert k v ((k', v') :: tl) = (k', v') :: insert k v tl := by
  have hb : (k == k') = false := by simpa using h
  simp [insert, hb]

theorem erase_cons_self (k : α) (v' : β) (tl : List (α × β)) :
    erase k ((k, v') :: tl) = tl := by simp [erase]

theorem erase_cons_ne {k k' : α} (h : k ≠ k') (v' : β) (tl : List (α × β)) :
    erase k ((k', v') :: tl) = (k', v') :: erase k tl := by
  have hb : (k == k') = false := by simpa using h
  simp [erase, hb]

theorem keys_insert (k : α) (v : β) (l : List (α × β)) :
    ∀ j, j ∈ (insert k v l).map Prod.fst ↔ j = k ∨ j ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [insert]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    intro j
    by_cases hk : k = k'
    · subst hk; rw [insert_cons_self]; simp
    · rw [insert_cons_ne hk, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem keysDistinct_insert (k : α) (v : β) {l : List (α × β)} (h : KeysDistinct l) :
    KeysDistinct (insert k v l) := by
  induction l with
  | nil => simp [insert, KeysDistinct]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [KeysDistinct, List.map_cons, List.nodup_cons] at h
    by_cases hk : k = k'
    · subst hk
      rw [insert_cons_self]
      simpa [KeysDistinct] using h
    · rw [insert_cons_ne hk]
      simp only [KeysDistinct, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      rw [keys_insert]
      rintro (h' | h')
      · exact hk h'.symm
      · exact h.1 h'

theorem keys_erase_subset (k : α) (l : List (α × β)) :
    ∀ j, j ∈ (erase k l).map Prod.fst → j ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [erase]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    intro j
    by_cases hk : k = k'
    · subst hk
      rw [erase_cons_self, List.map_cons, List.mem_cons]
      exact Or.inr
    · rw [erase_cons_ne hk, List.map_cons, List.mem_cons, List.map_cons, List.mem_cons]
      rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (ih j h)

theorem keysDistinct_erase (k : α) {l : List (α × β)} (h : KeysDistinct l) :
    KeysDistinct (erase k l) := by
  induction l with
  | nil => simp [erase, KeysDistinct]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [KeysDistinct, List.map_cons, List.nodup_cons] at h
    by_cases hk : k = k'
    · subst hk
      rw [erase_cons_self]
      exact h.2
    · rw [erase_cons_ne hk]
      simp only [KeysDistinct, List.map_cons, List.nodup_cons]
      exact ⟨fun h' => h.1 (keys_erase_subset k tl _ h'), ih h.2⟩

theorem lookup_erase_self {k : α} {l : List (α × β)} (h : KeysDistinct l) :
    lookup k (erase k l) = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    simp only [KeysDistinct, List.map_cons, List.nodup_cons] at h
    by_cases hk : k = k'
    · subst hk
      simpa [erase] using lookup_eq_none_of_not_mem h.1
    · have hb : (k == k') = false := by simpa using hk
      simp [erase, hb, lookup, ih h.2]

/-- Insert a list of bindings left to right, as `|++` does. -/
def insertMany : List α → List β → List (α × β) → List (α × β)
  | k :: ks, v :: vs, l => insertMany ks vs (insert k v l)
  | _, _, l => l

theorem lookup_insertMany_of_not_mem {j : α} (ks : List α) (vs : List β) (l : List (α × β))
    (h : j ∉ ks) : lookup j (insertMany ks vs l) = lookup j l := by
  induction ks generalizing vs l with
  | nil => simp [insertMany]
  | cons k ks ih =>
    cases vs with
    | nil => simp [insertMany]
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [insertMany]
      rw [ih _ _ h.2, lookup_insert_ne h.1]

theorem map_lookup_insertMany (ks : List α) (vs : List β) (l : List (α × β))
    (hd : ks.Nodup) (hl : ks.length = vs.length) :
    ks.map (fun k => lookup k (insertMany ks vs l)) = vs.map some := by
  induction ks generalizing vs l with
  | nil => cases vs <;> simp_all
  | cons k ks ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.nodup_cons] at hd
      simp only [insertMany, List.map_cons, List.cons.injEq]
      refine ⟨?_, ih vs _ hd.2 (by simpa using hl)⟩
      rw [lookup_insertMany_of_not_mem _ _ _ hd.1, lookup_insert_self]

theorem lookup_insertMany_isSome (ks : List α) (vs : List β) (l : List (α × β)) (j : α)
    (h : (lookup j l).isSome) : (lookup j (insertMany ks vs l)).isSome := by
  induction ks generalizing vs l with
  | nil => simpa [insertMany] using h
  | cons k ks ih =>
    cases vs with
    | nil => simpa [insertMany] using h
    | cons v vs =>
      simp only [insertMany]
      apply ih
      rw [lookup_insert]
      split <;> simp [h]

theorem allDistinct_iff_nodup (l : List α) : allDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [allDistinct]
  | cons x xs ih =>
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      intro hm
      have : xs.any (fun y => x == y) = true := List.any_eq_true.mpr ⟨x, hm, by simp⟩
      simp [this] at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases hany : xs.any (fun y => x == y) with
      | false => rfl
      | true =>
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hany
        have : x = y := by simpa using hxy
        subst this
        exact absurd hy h1

theorem lookup_zip_of_nodup (ks : List α) (vs : List β) (hl : ks.length = vs.length)
    (hd : ks.Nodup) : ks.map (fun k => lookup k (ks.zip vs)) = vs.map some := by
  induction ks generalizing vs with
  | nil => cases vs <;> simp_all
  | cons k ks ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.nodup_cons] at hd
      simp only [List.zip_cons_cons, List.map_cons, lookup, beq_self_eq_true, ite_true,
        List.cons.injEq, true_and]
      rw [← ih vs (by simpa using hl) hd.2]
      apply List.map_congr_left
      intro j hj
      have : (j == k) = false := by
        simpa using fun (h : j = k) => hd.1 (h ▸ hj)
      simp [this]

end Assoc

theorem keysDistinct_zip {α β : Type} (ks : List α) (vs : List β) (hd : ks.Nodup) :
    KeysDistinct (ks.zip vs) := by
  unfold KeysDistinct
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      simp only [List.nodup_cons] at hd
      simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun h => hd.1 ?_, ih vs hd.2⟩
      obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp h
      exact (List.of_mem_zip hm).1

namespace Pan

theorem foldl_add_size (f : Shape → Nat) (a : Nat) (l : List Shape) :
    l.foldl (fun total shape => total + f shape) a =
      a + l.foldl (fun total shape => total + f shape) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, ih (0 + f x)]; omega

theorem sizeOfShape_one : sizeOfShape .One = 1 := by rw [sizeOfShape]

theorem sizeOfShape_comb_nil : sizeOfShape (.Comb []) = 0 := by rw [sizeOfShape]; rfl

theorem sizeOfShape_comb_cons (sh : Shape) (shs : List Shape) :
    sizeOfShape (.Comb (sh :: shs)) = sizeOfShape sh + sizeOfShape (.Comb shs) := by
  rw [sizeOfShape, sizeOfShape.eq_2 shs, List.foldl_cons, foldl_add_size]
  omega

mutual
theorem shapeEq_eq : (a b : Shape) → shapeEq a b = true → a = b
  | .One, .One, _ => rfl
  | .Comb xs, .Comb ys, h => by rw [shapeEq] at h; rw [shapesEq_eq xs ys h]
  | .One, .Comb _, h => by simp [shapeEq] at h
  | .Comb _, .One, h => by simp [shapeEq] at h

theorem shapesEq_eq : (xs ys : List Shape) → shapesEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [shapesEq, Bool.and_eq_true] at h
    rw [shapeEq_eq x y h.1, shapesEq_eq xs ys h.2]
  | [], _ :: _, h => by simp [shapesEq] at h
  | _ :: _, [], h => by simp [shapesEq] at h
end

theorem shapeOf_val (w : WordLab) : shapeOf (.Val w) = .One := by
  cases w; rw [shapeOf]

theorem shapeOf_struct (vs : List Value) : shapeOf (.Struct vs) = .Comb (vs.map shapeOf) := by
  rw [shapeOf]

theorem flatten_val (w : WordLab) : flatten (.Val w) = [w] := by rw [flatten]

theorem flatten_struct_nil : flatten (.Struct []) = [] := by rw [flatten]; rfl

theorem flatten_struct_cons (v : Value) (vs : List Value) :
    flatten (.Struct (v :: vs)) = flatten v ++ flatten (.Struct vs) := by
  rw [flatten, flatten.eq_2 vs, List.foldr_cons]

theorem Value.induct {P : Value → Prop} (val : ∀ w, P (.Val w))
    (struct : ∀ vs, (∀ v ∈ vs, P v) → P (.Struct vs)) : ∀ v, P v := by
  intro v
  refine Value.rec (motive_1 := P) (motive_2 := fun vs => ∀ v ∈ vs, P v)
    val (fun vs ih => struct vs ih) ?_ ?_ v
  · intro v hv; cases hv
  · intro h t ih1 ih2 v hv
    cases hv with
    | head => exact ih1
    | tail _ h' => exact ih2 v h'

theorem length_flatten (v : Value) : (flatten v).length = sizeOfShape (shapeOf v) := by
  induction v using Value.induct with
  | val w => rw [flatten_val, shapeOf_val, sizeOfShape_one]; rfl
  | struct vs ih =>
    rw [shapeOf_struct]
    induction vs with
    | nil => rw [flatten_struct_nil]; simp [sizeOfShape_comb_nil]
    | cons v vs ihv =>
      rw [flatten_struct_cons, List.map_cons, sizeOfShape_comb_cons, List.length_append,
        ih v (by simp), ihv (fun w hw => ih w (by simp [hw]))]

end Pan

end PanZk.Pancake
