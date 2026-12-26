import PanZk.Zkvm.CycleSound
import PanZk.Zkvm.KeyWeightDegree

/-! # The line degree of a registration: selection and the envelope

`docs/notes/cycle-degree.md` states that the registered polynomial of a
registration restricted to a line has degree at most 80 for a chain and 81
for a tree (the `hw`/`hc` premises of `CycleSound.adaptive` are 81 and 80
at the default play). A key list with a third selector, whose indices 4 to
7 hold deferred maps (a flat key's weight a verified leaf carries a claim
on), has degree 82 and is checked by a play of quotient degree 80
(`adaptive_premises` at `deg = 80`).
The argument has three parts.

1. **Selection** (`maps_bounded`): the listed keys' maps are blended over
   the key list's selector coordinates (`CycleKeyList.select`, one `lerp`
   per selector), which adds one degree per selector to the keys' own maps
   (`KeyList.degree`). So the blended weight has degree `79 + s` and the
   correction `78 + s` over `s` selectors, from `Bounded 79` and
   `Bounded 78` for each listed key: 80 and 79 for a chain (one
   selector), 81 and 80 for a tree (two).
2. **The envelope** (`KeyWeightDegree.row_le`, `tableMax_le`): the note's
   per-contribution table (`rowBounds`) has every entry at most 79 for every
   registration inside the envelope `Maps::check` enforces.
3. **Per contribution** (`KeyWeightDegree.key_degree`): the Lean evaluator
   of one key, `KeyWeight.Key.weight` and `Key.correction` (`Query::evaluate_at`
   with lifted powers), has each contribution within its row of the table at
   every point whose coordinates are affine along lines, for every key the
   envelope admits (`Key.Fits`).

`list_degree` composes 1 and 2 from `KeyDegree` of the listed maps;
`evaluated_degree` takes the listed maps to be the Lean evaluator of keys
inside the envelope and discharges `KeyDegree` by 3. `full_field_of_maps`
is the failure count from each listed map's own bound, for a deferred map
that is no key's (a flat key's weight: `Solana.SlotLeaf.slot_failures`). Whether the receiver's
`Maps::at` computes `KeyWeight.Key.weight` is the open part: until it runs
the Lean definition (compiled or emitted), `KeyWeight.lean` is a
definition the Rust `linear_query` is written against.
-/

namespace PanZk.Zkvm.CycleDegree

open PanZk.Zkvm.CycleSound PanZk.Zkvm.LineFold PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.CycleKeyList (bounded_mono select_degree)
open PanZk.Zkvm.KeyWeight PanZk.Zkvm.KeyWeightDegree

set_option autoImplicit false

variable {ι : Type}

/-! ## Selection -/

/-- **The registration's maps from the keys' own.** Over `s` selectors the
    blended weight has degree `79 + s` and the correction `78 + s` along
    every line when each listed key's have `79` and `78`. -/
theorem maps_bounded (K : KeyList ι)
    (hw : ∀ k < 2 ^ K.sel.length, Bounded 79 (K.maps k).weight)
    (hc : ∀ k < 2 ^ K.sel.length, Bounded 78 (K.maps k).correction) :
    Bounded (79 + K.sel.length) K.blended.weight ∧ Bounded (78 + K.sel.length) K.blended.correction :=
  ⟨select_degree K.sel _ hw, select_degree K.sel _ hc⟩

/-- A play of quotient degree `deg` meets `adaptive`'s premises
    `Bounded (deg + 2)` and `Bounded (deg + 1)` for a key list of at most
    `deg - 77` selectors: the default play (`deg = 79`, line degree 81)
    for a chain or a tree, `deg = 80` (82) for a tree with up to four
    deferred maps beside its four keys over a third selector. -/
theorem adaptive_premises {deg : Nat} (K : KeyList ι) (hs : K.sel.length + 77 ≤ deg)
    (h : Bounded (79 + K.sel.length) K.blended.weight ∧ Bounded (78 + K.sel.length) K.blended.correction) :
    Bounded (deg + 2) K.blended.weight ∧ Bounded (deg + 1) K.blended.correction :=
  ⟨bounded_mono h.1 (by omega), bounded_mono h.2 (by omega)⟩

/-! ## The keys' own degree

The table, its envelope and `KeyDegree` are in `PanZk.Zkvm.KeyWeightDegree`,
with the theorem `key_degree` that discharges `KeyDegree` for the Lean
evaluator of any key inside the envelope. -/

theorem key_le (e : Envelope) (m : Maps ι) (h : KeyDegree e m) :
    Bounded 79 m.weight ∧ Bounded 78 m.correction :=
  ⟨h.1.le (tableMax_le e), h.2.le (by have := tableMax_le e; omega)⟩

/-- **The line degree of a registration.** Every registration inside the
    envelope whose listed keys satisfy `KeyDegree` has blended maps of
    degree at most `79` plus its number of selectors (weight) and `78`
    plus that number (correction) along every line. -/
theorem list_degree (e : Envelope) (K : KeyList ι) (h : ∀ k < 2 ^ K.sel.length, KeyDegree e (K.maps k)) :
    Bounded (79 + K.sel.length) K.blended.weight ∧ Bounded (78 + K.sel.length) K.blended.correction :=
  maps_bounded K (fun k hk => (key_le e _ (h k hk)).1) (fun k hk => (key_le e _ (h k hk)).2)

/-- Keys whose maps are the Lean evaluator (`KeyWeight.Key.maps`) of a key
    inside the envelope, each at a point whose coordinates have degree at
    most one along lines. -/
def Evaluated (e : Envelope) (c : Consts E) (m : Maps ι) : Prop :=
  ∃ (key : Key) (P : KeyWeight.Point (Co ι)), m = key.maps c P ∧ P.Ok ∧ key.Fits e P.rho.length ∧
    P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R

/-- The maps of a key that passes the validation, at a point that the verifier draws. -/
theorem evaluated_of_drawn {e : Envelope} (c : Consts E) {key : Key} {P : KeyWeight.Point (Co ι)} (drawn : ∀ p ∈ P.all, Drawn p)
    (fits : key.Fits e P.rho.length) (ram : P.tauR.length + P.tauL.length + P.tauP.length ≤ e.R) : Evaluated e c (key.maps c P) :=
  ⟨key, P, rfl, KeyWeight.Point.ok_of_drawn drawn, fits, ram⟩

theorem Evaluated.degree {e : Envelope} {c : Consts E} {m : Maps ι} (h : Evaluated e c m) :
    KeyDegree e m := by
  obtain ⟨key, P, rfl, hP, hk, hR⟩ := h
  exact key_degree c key e P hP hk hR

/-- **The line degree of a registration of evaluated keys.** When each
    listed map is the Lean evaluator of a key inside the envelope, the
    blended maps have degree at most `79` and `78` plus the number of
    selectors. -/
theorem evaluated_degree (e : Envelope) (c : Consts E) (K : KeyList ι)
    (h : ∀ k < 2 ^ K.sel.length, Evaluated e c (K.maps k)) :
    Bounded (79 + K.sel.length) K.blended.weight ∧ Bounded (78 + K.sel.length) K.blended.correction :=
  list_degree e K fun k hk => (h k hk).degree

set_option exponentiation.threshold 321 in
/-- **The failure count from each listed map's own degree.** `CycleSound.full_field`
    for a play of quotient degree `deg` and a registration of at most
    `deg - 77` selectors whose listed maps each have weight of degree at
    most 79 and correction at most 78 along every line. A listed map that
    is not a key's (`KeyWeight.Key`), such as a flat key's weight map that a
    verified leaf carries a claim on, enters with its own bound here;
    keys inside the envelope enter through `key_le`
    (`full_field_of_envelope`). -/
theorem full_field_of_maps {deg : Nat} (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (K : KeyList ι) (p : Play ι deg) (κ : Kind) (count : PanZk.Zkvm.CycleCounter.Counter) (rounds : Nat)
    (hs : K.sel.length + 77 ≤ deg)
    (hw : ∀ k < 2 ^ K.sel.length, Bounded 79 (K.maps k).weight)
    (hc : ∀ k < 2 ^ K.sel.length, Bounded 78 (K.maps k).correction) :
    failures A R J L H G K p κ count rounds Dsig.BinField.BinExt320.elems * 2^320 ≤
      (deg + 2) * rounds * (2^320)^rounds :=
  full_field A R J L H G K p κ count rounds (adaptive_premises K hs (maps_bounded K hw hc)).1
    (adaptive_premises K hs (maps_bounded K hw hc)).2

set_option exponentiation.threshold 321 in
/-- `full_field_of_maps` with its degree premises discharged by the
    envelope and `KeyDegree` of the listed maps (for example by
    `Evaluated.degree`). -/
theorem full_field_of_envelope {deg : Nat} (A : Type) (R : List Word → List Word → List Word → Prop)
    (J : List Word → List Word → List Word → List Word → Prop)
    (L : Leaf) (H : Compress) (G : Combine)
    (K : KeyList ι) (p : Play ι deg) (κ : Kind) (count : PanZk.Zkvm.CycleCounter.Counter) (rounds : Nat)
    (e : Envelope) (hs : K.sel.length + 77 ≤ deg) (h : ∀ k < 2 ^ K.sel.length, KeyDegree e (K.maps k)) :
    failures A R J L H G K p κ count rounds Dsig.BinField.BinExt320.elems * 2^320 ≤
      (deg + 2) * rounds * (2^320)^rounds :=
  full_field_of_maps A R J L H G K p κ count rounds hs (fun k hk => (key_le e _ (h k hk)).1)
    (fun k hk => (key_le e _ (h k hk)).2)

#assert_std_axioms maps_bounded adaptive_premises key_le list_degree evaluated_degree full_field_of_maps
  full_field_of_envelope

end PanZk.Zkvm.CycleDegree
