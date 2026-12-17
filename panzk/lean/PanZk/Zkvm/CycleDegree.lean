import PanZk.Zkvm.CycleSound
import PanZk.Zkvm.KeyWeightDegree

/-! # The line degree of a registration: selection and the envelope

`docs/notes/cycle-degree.md` states that the registered polynomial of a
tree restricted to a line has degree at most 81 (the `hw`/`hc` premises
of `CycleSound.adaptive`). The argument has three parts.

1. **Selection** (`blend_bounded`, `maps_bounded`): the four keys' maps are
   blended by two selector coordinates (`CycleSound.blend`, one `lerp` per
   selector), which adds exactly two to the degree of the keys' own maps.
   So `Bounded 81 k.maps.weight` and `Bounded 80 k.maps.correction` follow
   from `Bounded 79` and `Bounded 78` for each key.
2. **The envelope** (`KeyWeightDegree.row_le`, `tableMax_le`): the note's
   per-contribution table (`rowBounds`) has every entry at most 79 for every
   registration inside the envelope `Maps::check` enforces.
3. **Per contribution** (`KeyWeightDegree.key_degree`): the Lean evaluator
   of one key, `KeyWeight.Key.weight` and `Key.correction` (`Query::evaluate_at`
   with lifted powers), has each contribution within its row of the table at
   every point whose coordinates are affine along lines, for every key the
   envelope admits (`Key.Fits`).

`tree_degree` composes 1 and 2 from `KeyDegree` of the four maps;
`evaluated_degree` takes the four maps to be the Lean evaluator of keys
inside the envelope and discharges `KeyDegree` by 3. Whether the receiver's
`Maps::at` computes `KeyWeight.Key.weight` is the open part: until it runs
the Lean definition (compiled or emitted), `KeyWeight.lean` is a
definition the Rust `linear_query` is written against.
-/

namespace PanZk.Zkvm.CycleDegree

open PanZk.Zkvm.CycleSound PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.KeyWeight PanZk.Zkvm.KeyWeightDegree

set_option autoImplicit false

variable {ι : Type}

/-! ## Selection -/

theorem lerp_bounded {d : Nat} (s : ι) {f g : (ι → E) → E} (hf : Bounded d f) (hg : Bounded d g) :
    Bounded (d + 1) (fun x => lerp (f x) (g x) (x s)) := by
  have hsum : Bounded d (fun x => f x + g x) := by simpa using hf.plus hg
  have hprod : Bounded (1 + d) (fun x => x s * (f x + g x)) := (coord s).times hsum
  have h := hf.plus hprod
  have e : max d (1 + d) = d + 1 := by omega
  rw [e] at h
  simpa [lerp] using h

/-- Two selectors add two degrees to the four maps, off the Boolean cube
    as on it. -/
theorem blend_bounded {d : Nat} (lo hi : ι) {f g h i : (ι → E) → E}
    (hf : Bounded d f) (hg : Bounded d g) (hh : Bounded d h) (hi' : Bounded d i) :
    Bounded (d + 2) (blend lo hi f g h i) := by
  have a := lerp_bounded lo hf hg
  have b := lerp_bounded lo hh hi'
  have c := lerp_bounded hi a b
  have e : blend lo hi f g h i = fun x => lerp (lerp (f x) (g x) (x lo)) (lerp (h x) (i x) (x lo)) (x hi) := rfl
  rw [e]; exact c

/-- The registration's maps from the keys' own: `adaptive`'s premises
    `Bounded 81 k.maps.weight`, `Bounded 80 k.maps.correction` from
    `Bounded 79` and `Bounded 78` for each of the four keys. -/
theorem maps_bounded (k : Keys ι)
    (hw : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], Bounded 79 m.weight)
    (hc : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], Bounded 78 m.correction) :
    Bounded 81 k.maps.weight ∧ Bounded 80 k.maps.correction :=
  ⟨blend_bounded k.lo k.hi (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)) (hw _ (by simp)),
   blend_bounded k.lo k.hi (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp))⟩

/-! ## The keys' own degree

The table, its envelope and `KeyDegree` are in `PanZk.Zkvm.KeyWeightDegree`,
with the theorem `key_degree` that discharges `KeyDegree` for the Lean
evaluator of any key inside the envelope. -/

theorem key_le (e : Envelope) (m : Maps ι) (h : KeyDegree e m) :
    Bounded 79 m.weight ∧ Bounded 78 m.correction :=
  ⟨h.1.le (tableMax_le e), h.2.le (by have := tableMax_le e; omega)⟩

/-- **The line degree of a registration.** Every registration inside the
    envelope whose four keys satisfy `KeyDegree` meets the degree premises
    of `CycleSound.adaptive`: its blended maps have degree at most 81
    (weight) and 80 (correction) along every line. -/
theorem tree_degree (e : Envelope) (k : Keys ι)
    (h : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], KeyDegree e m) :
    Bounded 81 k.maps.weight ∧ Bounded 80 k.maps.correction :=
  maps_bounded k (fun m hm => (key_le e m (h m hm)).1) (fun m hm => (key_le e m (h m hm)).2)

/-- Keys whose maps are the Lean evaluator (`KeyWeight.Key.maps`) of a key
    inside the envelope, each at a point whose coordinates have degree at
    most one along lines. -/
def Evaluated (e : Envelope) (c : Consts E) (m : Maps ι) : Prop :=
  ∃ (key : Key) (P : KeyWeight.Point (Co ι)), m = key.maps c P ∧ P.Ok ∧ key.Fits e P.rho.length ∧
    P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R

theorem Evaluated.degree {e : Envelope} {c : Consts E} {m : Maps ι} (h : Evaluated e c m) :
    KeyDegree e m := by
  obtain ⟨key, P, rfl, hP, hk, hR⟩ := h
  exact key_degree c key e P hP hk hR

/-- **The line degree of a registration of evaluated keys.** When each of
    the four maps is the Lean evaluator of a key inside the envelope, the
    blended maps have degree at most 81 (weight) and 80 (correction). -/
theorem evaluated_degree (e : Envelope) (c : Consts E) (k : Keys ι)
    (h : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], Evaluated e c m) :
    Bounded 81 k.maps.weight ∧ Bounded 80 k.maps.correction :=
  tree_degree e k fun m hm => (h m hm).degree

set_option exponentiation.threshold 321 in
/-- `CycleSound.full_field` with its degree premises discharged by the
    envelope and `KeyDegree` of the four keys (for example by
    `Evaluated.degree`). -/
theorem full_field_of_envelope (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (k : Keys ι) (p : Play ι) (κ : Kind) (count : PanZk.Zkvm.CycleCounter.Counter) (rounds : Nat)
    (e : Envelope) (h : ∀ m ∈ [k.first, k.later, k.merge, k.pooled], KeyDegree e m) :
    failures A R J L H G k p κ count rounds Dsig.BinField.BinExt320.elems * 2^320 ≤
      81 * rounds * (2^320)^rounds :=
  full_field A R J L H G k p κ count rounds (tree_degree e k h).1 (tree_degree e k h).2

end PanZk.Zkvm.CycleDegree
