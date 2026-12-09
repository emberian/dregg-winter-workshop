/-
# `Dsig.Piop.PointerLinkBinExt` — the pointer link's bounds over `GF(2^320)`

The mirror lemma, the batched one-hot check and the lookup link at `R = BinExt320`, challenges
drawn from all `2^320` elements; and the zero chunk, which passes the mirror identity at every
Boolean point, caught at the point `g = binNode 2 ∉ {0, 1}`.
-/
import Dsig.Piop.PointerLinkRust
import Dsig.Piop.TwistEndToEndChar2

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps

/-- **Mirror lemma over `GF(2^320)`.** A chunk that is not one-hot passes the mirror identity on
at most a `2w / 2^320` fraction of the points. -/
theorem mirror_rejects_binExt (e : Nat → BinExt320) (w : Nat) (hbad : ¬ OneHot e w) :
    ((tuples BinExt320.elems w).filter (fun xs => decide (mirrorDefect e xs = zero))).length * 2 ^ 320
      ≤ (2 * w) * (2 ^ 320) ^ w := by
  have h := mirror_rejects binExt_char2 BinExt320.elems BinExt320.nodup_elems e w hbad
  rwa [BinExt320.length_elems] at h

/-- **Batched one-hot check over `GF(2^320)`.** -/
theorem batched_onehot_rejects_binExt (chunk : Nat → Nat → Nat → BinExt320)
    (width shift : Nat → Nat) (w m Q q₀ u₀ : Nat) (hq : q₀ < Q) (hu : u₀ < 2 ^ m)
    (hslice : shift q₀ + width q₀ ≤ w) (hbad : ¬ OneHot (chunk q₀ u₀) (width q₀)) :
    ((tuples BinExt320.elems (w + (m + Q))).filter (fun z => decide
        (batchedMirror chunk width shift Q (z.take w) ((z.drop w).take m) ((z.drop w).drop m)
          = zero))).length * 2 ^ 320
      ≤ (2 * width q₀ + (m + Q)) * (2 ^ 320) ^ (w + (m + Q)) := by
  have h := batched_onehot_rejects binExt_char2 BinExt320.elems BinExt320.nodup_elems chunk width
    shift w m Q q₀ u₀ hq hu hslice hbad
  rwa [BinExt320.length_elems] at h

/-- The element `g = binNode 2` of the grid `{0, 1, g}`. -/
theorem binNode_two_ne_zero : binNode 2 ≠ (zero : BinExt320) := by decide +kernel

theorem binNode_two_ne_one : binNode 2 ≠ (one : BinExt320) := by decide +kernel

/-- The zero chunk of width 1 violates the identity at `g`: `0 · 0 ≠ g (1 - g)`. -/
theorem zero_chunk_violates_binExt :
    mirrorDefect (fun _ => (zero : BinExt320)) [binNode 2] ≠ zero := by decide +kernel

/-- The weight-three chunk `{1, 2, 3}` of width 2 violates it at the Boolean point `(1, 0)`. -/
theorem weightThree_violates_binExt :
    mirrorDefect (fun j => if 1 ≤ j ∧ j ≤ 3 then (one : BinExt320) else zero) [one, zero] ≠ zero := by
  decide +kernel

/-- A one-hot chunk satisfies it at the non-Boolean point `(g, g)`. -/
theorem onehot_satisfies_binExt :
    mirrorDefect (ind 2 : Nat → BinExt320) [binNode 2, binNode 2] = zero :=
  mirrorDefect_onehot _ _ ⟨2, by decide, fun _ _ => rfl⟩

end Dsig.Piop.PointerLink
