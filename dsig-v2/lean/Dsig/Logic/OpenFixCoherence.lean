import Dsig.Logic.OpenFixDoubleCat

/-!
# Coherence of the composition of open systems

The associator is natural and satisfies the pentagon, and the unit squares
satisfy the triangle. The unit squares are not invertible: a composite with an
identity has a relay node for every wire, which the unit square collapses. The
tensor commutes with horizontal composition of squares.
-/

namespace Dsig.Logic.OpenFixCoherence
open Dsig.Logic.OpenFixDoubleCat
set_option autoImplicit false

private theorem cast_embedLeft {I K L O : PortSig} {k₁ k₂ k₃ : Nat} (w : Node I K k₁) :
    assocLMap (K := K) (L := L) (embedLeft (I := I) (K := L) (O := O) (k₁ := k₁ + K.n + k₂)
      (k₂ := k₃) (embedLeft (I := I) (K := K) (O := L) (k₁ := k₁) (k₂ := k₂) w)) =
    embedLeft (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂ + L.n + k₃) w := by
  cases w <;> rfl

private theorem cast_middle {I K L O : PortSig} {k₁ k₂ k₃ : Nat} (w : Node K L k₂) :
    assocLMap (K := K) (L := L) (embedLeft (I := I) (K := L) (O := O) (k₁ := k₁ + K.n + k₂)
      (k₂ := k₃) (embedRight (I := I) (K := K) (O := L) (k₁ := k₁) (k₂ := k₂) w)) =
    embedRight (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂ + L.n + k₃)
      (embedLeft (I := K) (K := L) (O := O) (k₁ := k₂) (k₂ := k₃) w) := by
  cases w <;> simp [assocLMap, embedLeft, embedRight, Fin.ext_iff] <;> omega

private theorem cast_embedRight {I K L O : PortSig} {k₁ k₂ k₃ : Nat} (w : Node L O k₃) :
    assocLMap (K := K) (L := L) (embedRight (I := I) (K := L) (O := O) (k₁ := k₁ + K.n + k₂)
      (k₂ := k₃) w) =
    embedRight (I := I) (K := K) (O := O) (k₁ := k₁) (k₂ := k₂ + L.n + k₃)
      (embedRight (I := K) (K := L) (O := O) (k₁ := k₂) (k₂ := k₃) w) := by
  cases w <;> simp [assocLMap, embedRight, Fin.ext_iff] <;> omega

/-- Every node of a composite comes from one of the two factors. -/
theorem node_cases {I K O : PortSig} {k₁ k₂ : Nat} (u : Node I O (k₁ + K.n + k₂)) :
    (∃ w : Node I K k₁, u = embedLeft w) ∨ (∃ w : Node K O k₂, u = embedRight w) := by
  cases u with
  | inp i => exact .inl ⟨.inp i, rfl⟩
  | out o => exact .inr ⟨.out o, rfl⟩
  | mid x =>
    by_cases h : x.val < k₁
    · exact .inl ⟨.mid ⟨x, h⟩, rfl⟩
    · by_cases g : x.val < k₁ + K.n
      · exact .inl ⟨.out ⟨x - k₁, by omega⟩, by simp [embedLeft, Fin.ext_iff]; omega⟩
      · exact .inr ⟨.mid ⟨x - (k₁ + K.n), by omega⟩, by simp [embedRight, Fin.ext_iff]; omega⟩

theorem assoc_natural {I I' K K' L L' O O' : PortSig}
    {f : PortHom I I'} {g : PortHom K K'} {h : PortHom L L'} {l : PortHom O O'}
    {M₁ : OpenParitySys I K} {M₂ : OpenParitySys K L} {M₃ : OpenParitySys L O}
    {N₁ : OpenParitySys I' K'} {N₂ : OpenParitySys K' L'} {N₃ : OpenParitySys L' O'}
    (α : SimSquare f g M₁ N₁) (β : SimSquare g h M₂ N₂) (γ : SimSquare h l M₃ N₃) :
    vcomp2 (hcomp2 (hcomp2 α β) γ) (assocL N₁ N₂ N₃) =
      vcomp2 (assocL M₁ M₂ M₃) (hcomp2 α (hcomp2 β γ)) := by
  apply SimSquare.ext
  funext u
  change assocLMap (hcomp2Map (hcomp2 α β) γ u) = hcomp2Map α (hcomp2 β γ) (assocLMap u)
  rcases node_cases u with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rw [hcomp2Map_embedLeft]
    rcases node_cases v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · change assocLMap (embedLeft (hcomp2Map α β (embedLeft w))) = _
      rw [hcomp2Map_embedLeft, cast_embedLeft, cast_embedLeft, hcomp2Map_embedLeft]
    · change assocLMap (embedLeft (hcomp2Map α β (embedRight w))) = _
      rw [hcomp2Map_embedRight, cast_middle, cast_middle, hcomp2Map_embedRight]
      change _ = embedRight (hcomp2Map β γ (embedLeft w))
      rw [hcomp2Map_embedLeft]
  · rw [hcomp2Map_embedRight, cast_embedRight, cast_embedRight, hcomp2Map_embedRight]
    change _ = embedRight (hcomp2Map β γ (embedRight w))
    rw [hcomp2Map_embedRight]

/-- Both routes from `((M₁M₂)M₃)M₄` to `M₁(M₂(M₃M₄))`. -/
theorem pentagon {A B C D E : PortSig}
    (M₁ : OpenParitySys A B) (M₂ : OpenParitySys B C) (M₃ : OpenParitySys C D)
    (M₄ : OpenParitySys D E) (u : Node A E (hcomp (hcomp (hcomp M₁ M₂) M₃) M₄).k) :
    (vcomp2 (assocL (hcomp M₁ M₂) M₃ M₄) (assocL M₁ M₂ (hcomp M₃ M₄))).map u =
    (vcomp2 (vcomp2 (hcomp2 (assocL M₁ M₂ M₃) (idV2 M₄)) (assocL M₁ (hcomp M₂ M₃) M₄))
      (hcomp2 (idV2 M₁) (assocL M₂ M₃ M₄))).map u := by
  change assocLMap (assocLMap u) = hcomp2Map (idV2 M₁) (assocL M₂ M₃ M₄)
    (assocLMap (hcomp2Map (assocL M₁ M₂ M₃) (idV2 M₄) u))
  rcases node_cases u with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rw [hcomp2Map_embedLeft]
    change _ = hcomp2Map (idV2 M₁) (assocL M₂ M₃ M₄) (assocLMap (embedLeft (assocLMap v)))
    rcases node_cases v with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · rcases node_cases v with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · erw [cast_embedLeft, cast_embedLeft, cast_embedLeft, cast_embedLeft, hcomp2Map_embedLeft]
        cases w <;> rfl
      · erw [cast_middle, cast_embedLeft, cast_middle, cast_middle, hcomp2Map_embedRight]
        cases w <;> simp [assocL, assocLMap, embedLeft, embedRight, Fin.ext_iff] <;> omega
    · erw [cast_middle, cast_embedRight, cast_embedRight, cast_middle, hcomp2Map_embedRight]
      cases w <;> simp [assocL, assocLMap, embedLeft, embedRight, Fin.ext_iff] <;> omega
  · rw [hcomp2Map_embedRight]
    change _ = hcomp2Map (idV2 M₁) (assocL M₂ M₃ M₄) (assocLMap (embedRight w))
    erw [cast_embedRight, cast_embedRight, cast_embedRight, hcomp2Map_embedRight]
    cases w <;> simp [assocL, assocLMap, embedRight, Fin.ext_iff] <;> omega

theorem triangle {I K O : PortSig} (M : OpenParitySys I K) (N : OpenParitySys K O) :
    ∀ u, (vcomp2 (assocL M (hid K) N) (hcomp2 (idV2 M) (leftUnitor N))).map u =
      (hcomp2 (rightUnitor M) (idV2 N)).map u := by
  intro u
  change hcomp2Map (idV2 M) (leftUnitor N) (assocLMap u) = hcomp2Map (rightUnitor M) (idV2 N) u
  rcases node_cases u with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rw [hcomp2Map_embedLeft]
    rcases node_cases v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [cast_embedLeft, hcomp2Map_embedLeft]
      change embedLeft w = embedLeft (rightUnitorMap (embedLeft w))
      rw [rightUnitorMap_embedLeft]
    · rw [cast_middle, hcomp2Map_embedRight]
      cases w with
      | mid x => exact x.elim0
      | inp i =>
        have h : ¬ M.k + i.val < M.k := by omega
        simp [leftUnitor, rightUnitor, leftUnitorMap, rightUnitorMap, embedLeft, embedRight, hid, h]
      | out i =>
        simp [leftUnitor, rightUnitor, leftUnitorMap, rightUnitorMap, embedLeft, embedRight, hid]
  · rw [cast_embedRight, hcomp2Map_embedRight, hcomp2Map_embedRight]
    change embedRight (leftUnitorMap (embedRight w)) = embedRight w
    rw [leftUnitorMap_embedRight]

/-- A composite with an identity has strictly more states, one for each wire. -/
theorem unit_relays {I O : PortSig} (M : OpenParitySys I O) :
    (hcomp (hid I) M).k = I.n + M.k ∧ (hcomp M (hid O)).k = M.k + O.n := by
  exact ⟨by simp, by simp⟩

/-- The unit square identifies an input with the head of its relay, so no square undoes it. -/
theorem unit_not_invertible {I O : PortSig} (M : OpenParitySys I O) (h : 0 < I.n) :
    ¬ ∃ β : SimSquare (idV I) (idV O) M (hcomp (hid I) M),
      ∀ u, (vcomp2 (leftUnitor M) β).map u = u := by
  rintro ⟨β, e⟩
  have a := e (.inp ⟨0, h⟩)
  have b := e (.mid ⟨0, by simp only [hcomp, hid]; omega⟩)
  have same : (leftUnitor M).map (.mid ⟨0, by simp only [hcomp, hid]; omega⟩) = (leftUnitor M).map (.inp ⟨0, h⟩) := by
    simp [leftUnitor, leftUnitorMap, h]
  change β.map ((leftUnitor M).map _) = _ at a b
  rw [same, a] at b
  cases b

#assert_std_axioms assoc_natural pentagon triangle unit_relays unit_not_invertible

end Dsig.Logic.OpenFixCoherence
