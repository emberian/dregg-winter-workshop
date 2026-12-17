-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3AirAdvance

/-!
# Straight-line code under a deeper stack, and the call-data word loader

* `pcore_extend`, `prun_extend`: a straight-line run that succeeds from a stack succeeds the same
  way with any words below it;
* `readF_ok`, `rows_stay`: `P3Wide.readF` over the byte tables is a loader `advance` takes
  (`P3AirAdvance.LoadOk`, `Stays`) for packets whose words the call data holds as little-endian
  limbs, 24 bytes apart.
-/

namespace Dreggference.Evm.P3AirRead
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
set_option autoImplicit false

theorem swap_append {l l' st : List Nat} {k : Nat} (h : List.swap l k = some l') :
    List.swap (l ++ st) k = some (l' ++ st) := by
  match l, h with
  | x :: xs, h =>
    cases hk : xs[k]? with
    | none => simp [List.swap, hk] at h
    | some y =>
      have hlt : k < xs.length := (List.getElem?_eq_some_iff.1 hk).1
      simp only [List.swap, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      simp only [List.cons_append, List.swap, List.getElem?_append_left hlt, hk, Option.bind_eq_bind,
        Option.bind_some, List.set_append_left _ _ hlt]

theorem pcore_extend (cd : Bytes) (n : Nat) (F : Nat → UInt8) (l st : List Nat) {σ : PS}
    (h : pcore cd n F l = some σ) : pcore cd n F (l ++ st) = some (σ.1, σ.2 ++ st) := by
  unfold pcore at h ⊢
  split at h
  · rename_i hn
    rw [ite_eq_left hn]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1, hv]; rfl
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · rename_i hn
      rw [ite_eq_left hn]
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [swap_append hv]; rfl
    · rename_i h2
      rw [ite_eq_right h2]
      split at h <;> (try cases h) <;> rfl

theorem prun_extend (cd : Bytes) (st : List Nat) :
    ∀ (s : EvmStmt) {F : Nat → UInt8} {l : List Nat} {σ : PS}, prun cd s (F, l) = some σ →
      prun cd s (F, l ++ st) = some (σ.1, σ.2 ++ st)
  | .skip, F, l, σ, h => by cases h; rfl
  | .prim (.pushBytes bs), F, l, σ, h => by
    simp only [prun, pstep] at h ⊢
    split at h
    · rename_i hb; rw [ite_eq_left hb]; cases h; rfl
    · cases h
  | .prim (.coreOp b), F, l, σ, h => pcore_extend cd b.toNat F l st h
  | .seq a b, F, l, σ, h => by
    simp only [prun] at h ⊢
    obtain ⟨⟨F1, l1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [prun_extend cd st a h1, Option.bind_some]
    exact prun_extend cd st b h2
  | .halt _, _, _, _, h => by cases h
  | .ifNz _ _, _, _, _, h => by cases h
  | .whileNz _ _, _, _, _, h => by cases h
  | .callFn _, _, _, _, h => by cases h

#assert_std_axioms prun_extend

/-! ## The call-data word loader -/

open Dreggference.Evm.ViewCall (HaltOk)
open Dreggference.Evm.Tactics (EvmHoare)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3WideRead (Rows Limbs readF_run readV_eq rowA hq)
open Dreggference.Evm.P3AirAdvance (LoadOk Stays AdvOut Scr)

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **`readF` loads a packet the call data holds**: word `k` of the packet, as three little-endian
eight-byte limbs at call-data byte `pos0 + 24 k`, over the byte tables at `table`. -/
theorem readF_ok (hR : HaltOk R) (pos0 K : Nat) (W : Nat → F)
    (hL : ∀ k, k < K → Limbs ctx.calldata (pos0 + 24 * k) (W k)) :
    LoadOk P3AirCommon.readF 24 pos0 K W (Rows 0x2400) fns ctx rank hidden R w := by
  intro sl hsl G st k hI hk hv
  have e := prun_extend ctx.calldata st _ (readF_run (T := 0x2400) (by decide) ctx.calldata G (p := sl)
    (by rcases hsl with rfl | rfl <;> decide))
  refine hq hR e fun t ht => ⟨G, ?_, fun _ _ => rfl⟩
  have := readV_eq (T := 0x2400) (by decide) hI (hL k hk)
  rw [hv] at ht
  simp only [List.cons_append, List.nil_append, this] at ht
  exact ht

/-- The byte tables survive a round's stores. -/
theorem rows_stay : Stays (Rows 0x2400) := fun G G' hI hk a e ha he => by
  rw [val_congr fun r r1 r2 => hk r (by unfold rowA at r1; omega)
    ⟨by unfold Scr; unfold rowA at r1; omega, by unfold rowA at r1; omega, by unfold rowA at r1; omega⟩]
  exact hI a e ha he

#assert_std_axioms readF_ok rows_stay
