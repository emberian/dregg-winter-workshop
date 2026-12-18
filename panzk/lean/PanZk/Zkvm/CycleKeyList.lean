import PanZk.Zkvm.LineFold
import PanZk.Zkvm.CycleCounter

/-!
# The keys a receipt runs under, as a list

A node of the recursive cycle verifies a child whatever key the child was proved under: the one
key-dependent value is the child's wiring map at the node's point, and that value is carried as
a claim (`LineFold`), to be checked once by the final receiver. A registration names its keys as
a list (`KeyList`): `2 ^ s` keys, each with its digest, its maps and (for a key that joins) its
arity, blended over `s` selector coordinates. The keys a receipt runs under are a list it names,
not a constant of the construction.

* `select sel f`: the maps `f 0, f 1, ..` blended over the selector coordinates `sel`, the first
  being the highest bit of a key's index. It is linear in each selector.
* `select_at`: at a point whose selectors hold the bits of `k` (`Selects`), the blend is map `k`.
  So a fresh claim made at a child of key `k` is a claim on that key's map (`KeyList.at_index`),
  and the one carried claim on the blended map binds every node to the key its index names.
  `Selects.lt`: such an index is one of the list's.
* `select_degree`: blending over `sel.length` selectors adds `sel.length` to the degree of the
  listed maps along a line. A key list of `2 ^ s` keys costs a fold `s` more quotient
  coefficients and the final receiver one evaluation of each listed key; a step's rows do not
  depend on the list.
* `selects_one`, `selects_two`: a chain registration (a leaf and a Step) is the instance at one
  selector, whose bit is the child's kind; a tree registration (a leaf, a Step, a Join over
  closed receipts and a shared-opening Join) the instance at two, the kind's two bits.

Which circuit a listed key's map is the wiring of, and that the key's digest is in the
receiver's registry (`Dsig.Compiler.SlabKey`), are the receiver's checks on the list the receipt
names; nothing here assumes them.
-/

namespace PanZk.Zkvm.CycleKeyList
open Dsig.Piop PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter

set_option autoImplicit false
variable {ι : Type}

/-- The maps `f 0, f 1, ..` blended over the selector coordinates `sel`. The first selector is
the highest bit of the index. -/
def select : List ι → (Nat → (ι → E) → E) → (ι → E) → E
  | [], f, x => f 0 x
  | i :: is, f, x => lerp (select is f x) (select is (fun k => f (k + 2 ^ is.length)) x) (x i)

/-- The selectors of `x` hold the bits of `k`. -/
def Selects : List ι → (ι → E) → Nat → Prop
  | [], _, k => k = 0
  | i :: is, x, k =>
    (x i = 0 ∧ Selects is x k) ∨ (x i = 1 ∧ ∃ r, k = r + 2 ^ is.length ∧ Selects is x r)

/-- **At the bits of `k`, the blend is map `k`.** -/
theorem select_at : ∀ (sel : List ι) (f : Nat → (ι → E) → E) (x : ι → E) (k : Nat),
    Selects sel x k → select sel f x = f k x
  | [], f, x, k, h => by
    have h : k = 0 := h
    subst h
    rfl
  | i :: is, f, x, k, h => by
    rcases h with ⟨hi, h⟩ | ⟨hi, r, rfl, h⟩
    · show lerp (select is f x) (select is (fun k => f (k + 2 ^ is.length)) x) (x i) = f k x
      rw [hi, lerp_zero, select_at is f x k h]
    · show lerp (select is f x) (select is (fun k => f (k + 2 ^ is.length)) x) (x i) =
        f (r + 2 ^ is.length) x
      rw [hi, lerp_one, select_at is (fun k => f (k + 2 ^ is.length)) x r h]

/-- **The selected index is one of the list's.** -/
theorem Selects.lt : ∀ {sel : List ι} {x : ι → E} {k : Nat}, Selects sel x k → k < 2 ^ sel.length
  | [], _, k, h => by
    have h : k = 0 := h
    simp [h]
  | _ :: is, _, _, h => by
    rcases h with ⟨_, h⟩ | ⟨_, r, rfl, h⟩
    · have := Selects.lt h
      simp only [List.length_cons, Nat.pow_succ]
      omega
    · have := Selects.lt h
      simp only [List.length_cons, Nat.pow_succ]
      omega

/-- All selectors zero select key 0. -/
theorem selects_zero : ∀ (sel : List ι), Selects sel (fun _ => 0) 0
  | [] => rfl
  | _ :: is => .inl ⟨rfl, selects_zero is⟩

theorem bounded_mono {d n : Nat} {f : (ι → E) → E} (h : Bounded d f) (le : d ≤ n) : Bounded n f :=
  fun x y => by
    obtain ⟨p, hp, hv⟩ := h x y
    exact ⟨p, Nat.le_trans hp (Nat.succ_le_succ le), hv⟩

/-- **Each selector adds one to the degree along a line.** Only the listed maps
(`k < 2 ^ sel.length`) count. -/
theorem select_degree {d : Nat} : ∀ (sel : List ι) (f : Nat → (ι → E) → E),
    (∀ k < 2 ^ sel.length, Bounded d (f k)) → Bounded (d + sel.length) (select sel f)
  | [], f, h => h 0 (by simp)
  | i :: is, f, h => by
    have h0 := select_degree is f fun k hk => h k (by simp only [List.length_cons, Nat.pow_succ]; omega)
    have h1 := select_degree is (fun k => f (k + 2 ^ is.length)) fun k hk =>
      h _ (by simp only [List.length_cons, Nat.pow_succ]; omega)
    have hs := (coord i).times (h0.plus h1)
    have := h0.plus hs
    exact bounded_mono this (by simp only [List.length_cons]; omega)

/-- **The keys a receipt runs under.** `2 ^ sel.length` keys blended over the selector
coordinates `sel`: key `k`'s maps, the digest of its spec, and its arity (the number of
children of a key that joins). Key 0 is the leaf, whose weight is zero at the zero point, so
the neutral carry holds of the blend. -/
structure KeyList (ι : Type) where
  sel : List ι
  maps : Nat → Maps ι
  digests : Nat → Digest
  fans : Nat → Nat
  zero : (maps 0).weight (fun _ => 0) = 0

/-- The one map the final receiver checks the carried claim on. -/
def KeyList.blended (K : KeyList ι) : Maps ι :=
  ⟨select K.sel fun k => (K.maps k).weight, select K.sel fun k => (K.maps k).correction⟩

/-- **A claim at the bits of `k` is a claim on key `k`.** -/
theorem KeyList.at_index (K : KeyList ι) (c : Claim ι) (k : Nat) (h : Selects K.sel c.x k) :
    c.Holds K.blended ↔ c.Holds (K.maps k) := by
  show c.val = select K.sel (fun k => (K.maps k).weight) c.x +
      c.mix * select K.sel (fun k => (K.maps k).correction) c.x ↔ _
  rw [select_at K.sel _ c.x k h, select_at K.sel _ c.x k h]
  exact Iff.rfl

/-- At the bits of `k`, the blended maps are key `k`'s. -/
theorem KeyList.maps_at (K : KeyList ι) (x : ι → E) (k : Nat) (h : Selects K.sel x k) :
    K.blended.weight x = (K.maps k).weight x ∧ K.blended.correction x = (K.maps k).correction x :=
  ⟨select_at K.sel _ x k h, select_at K.sel _ x k h⟩

/-- **Along a line the blended maps have the listed keys' degree plus the number of
selectors.** -/
theorem KeyList.degree (K : KeyList ι) {d : Nat}
    (hw : ∀ k < 2 ^ K.sel.length, Bounded d (K.maps k).weight)
    (hc : ∀ k < 2 ^ K.sel.length, Bounded d (K.maps k).correction) :
    Bounded (d + K.sel.length) K.blended.weight ∧ Bounded (d + K.sel.length) K.blended.correction :=
  ⟨select_degree K.sel _ hw, select_degree K.sel _ hc⟩

/-- **One selector: the chain registration.** A point whose selector `lo` is the bit of a
kind `k < 2` selects key `k`. -/
theorem selects_one (x : ι → E) (lo : ι) (k : Nat) (hk : k < 2)
    (h : x lo = if k = 1 then 1 else 0) : Selects [lo] x k := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact .inl ⟨by simpa using h, rfl⟩
  · exact .inr ⟨by simpa using h, 0, rfl, rfl⟩

/-- **Two selectors: the tree registration.** A point whose selectors `hi`, `lo` are the two
bits of a kind `k < 4` selects key `k`. -/
theorem selects_two (x : ι → E) (lo hi : ι) (k : Nat) (hk : k < 4)
    (hl : x lo = if k % 2 = 1 then 1 else 0) (hh : x hi = if k / 2 = 1 then 1 else 0) :
    Selects [hi, lo] x k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact .inl ⟨by simpa using hh, .inl ⟨by simpa using hl, rfl⟩⟩
  · exact .inl ⟨by simpa using hh, .inr ⟨by simpa using hl, 0, rfl, rfl⟩⟩
  · exact .inr ⟨by simpa using hh, 0, rfl, .inl ⟨by simpa using hl, rfl⟩⟩
  · exact .inr ⟨by simpa using hh, 1, rfl, .inr ⟨by simpa using hl, 0, rfl, rfl⟩⟩

/-- **Zero selectors in front.** A point whose coordinates `pre` are zero selects over
`pre ++ sel` what it selects over `sel`: a tree registration whose key list has a third
selector, set to zero at every fresh point, selects each of its four keys by the same two bits,
and its deferred maps (indices `2 ^ sel.length` and up) are selected by no fresh point. -/
theorem selects_append {x : ι → E} {sel : List ι} {k : Nat} :
    ∀ (pre : List ι), (∀ z ∈ pre, x z = 0) → Selects sel x k → Selects (pre ++ sel) x k
  | [], _, h => h
  | z :: pre, hz, h => .inl ⟨hz z List.mem_cons_self,
      selects_append pre (fun y hy => hz y (List.mem_cons_of_mem _ hy)) h⟩

#assert_std_axioms select_at Selects.lt selects_zero select_degree KeyList.at_index KeyList.maps_at
  KeyList.degree selects_one selects_two selects_append

end PanZk.Zkvm.CycleKeyList
