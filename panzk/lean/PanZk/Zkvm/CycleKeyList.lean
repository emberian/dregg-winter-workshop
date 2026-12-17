import PanZk.Zkvm.CycleSound

/-!
# A receipt over a list of keys

A node of the recursive cycle verifies a child whatever key the child was proved under: the one
key-dependent value is the child's wiring map at the node's point, and that value is carried as
a claim (`LineFold`), to be checked once by the final receiver. `CycleSound.Keys` fixes four
keys and blends their maps over two selector coordinates (`CycleSound.blend`). This module is the
same construction for any number of keys, so the keys a receipt runs under are a list it names,
not a constant of the construction.

* `select sel f`: the maps `f 0, f 1, ..` blended over the selector coordinates `sel`, the first
  being the highest bit of a key's index. It is linear in each selector.
* `select_at`: at a point whose selectors hold the bits of `k` (`Selects`), the blend is map `k`.
  So a fresh claim made at a child of key `k` is a claim on that key's map (`KeyList.at_index`),
  and the one carried claim on the blended map binds every node to the key its index names.
* `select_degree`: blending over `sel.length` selectors adds `sel.length` to the degree of the
  maps along a line. A key list of `2 ^ s` keys costs a fold `s` more quotient coefficients and
  the final receiver one evaluation of each listed key; a step's rows do not depend on the list.
* `blend_eq`, `keys_maps`: `CycleSound.blend` is `select` over `[hi, lo]`, and `Keys.maps` is the
  blended map of the four-key list `KeyList.ofKeys`, so the registered construction is the
  instance at two selectors.

Which circuit a listed key's map is the wiring of, and that the key's digest is in the
receiver's registry (`Dsig.Compiler.SlabKey`), are the receiver's checks on the list the receipt
names; nothing here assumes them.
-/

namespace PanZk.Zkvm.CycleKeyList
open Dsig.Piop PanZk.Zkvm.LineFold PanZk.Zkvm.CycleSound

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

theorem bounded_mono {d n : Nat} {f : (ι → E) → E} (h : Bounded d f) (le : d ≤ n) : Bounded n f :=
  fun x y => by
    obtain ⟨p, hp, hv⟩ := h x y
    exact ⟨p, Nat.le_trans hp (Nat.succ_le_succ le), hv⟩

/-- **Each selector adds one to the degree along a line.** -/
theorem select_degree {d : Nat} : ∀ (sel : List ι) (f : Nat → (ι → E) → E),
    (∀ k, Bounded d (f k)) → Bounded (d + sel.length) (select sel f)
  | [], f, h => h 0
  | i :: is, f, h => by
    have h0 := select_degree is f h
    have h1 := select_degree is (fun k => f (k + 2 ^ is.length)) fun k => h _
    have hs := (coord i).times (h0.plus h1)
    have := h0.plus hs
    exact bounded_mono this (by simp only [List.length_cons]; omega)

/-- `CycleSound.blend` is `select` over its two selectors. -/
theorem blend_eq (lo hi : ι) (f g h i : (ι → E) → E) :
    blend lo hi f g h i =
      select [hi, lo] (fun k => match k with | 0 => f | 1 => g | 2 => h | _ => i) := rfl

/-- The keys a receipt runs under: the selector coordinates and each key's maps. -/
structure KeyList (ι : Type) where
  sel : List ι
  maps : Nat → Maps ι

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

/-- Along a line the blended maps have the keys' degree plus the number of selectors. -/
theorem KeyList.degree (K : KeyList ι) {d : Nat}
    (hw : ∀ k, Bounded d (K.maps k).weight) (hc : ∀ k, Bounded d (K.maps k).correction) :
    Bounded (d + K.sel.length) K.blended.weight ∧ Bounded (d + K.sel.length) K.blended.correction :=
  ⟨select_degree K.sel _ hw, select_degree K.sel _ hc⟩

/-- The four registered keys as a list over `[hi, lo]`. -/
def KeyList.ofKeys (k : Keys ι) : KeyList ι :=
  ⟨[k.hi, k.lo], fun n => match n with | 0 => k.first | 1 => k.later | 2 => k.merge | _ => k.pooled⟩

/-- `Keys.maps` is the blended map of the four-key list. -/
theorem keys_maps (k : Keys ι) : k.maps = (KeyList.ofKeys k).blended := rfl

end PanZk.Zkvm.CycleKeyList
