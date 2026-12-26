-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Dispatch
import SolanaLift.Vault.Trace

/-!
# What a handler asks before it does anything

`Stm.asked` are the tests that a statement makes while it has only noted words of its own. `asked_first`: each held of the memory that the handler began with, outside of its words. So when it asks for as many accounts
or as many bytes of data (`atLeast`), a run that goes through was given them.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- The tests that are made first, of each entry that one holds; and whether the statement does no more than that and note words of its own. -/
def Stm.asked : Stm → List (List Test) × Bool
  | .skip => ([], true)
  | .st w (.lit p) o _ => ([], decide (heap + 288 ≤ (p + off (.ofNat o)).toNat ∧ (p + off (.ofNat o)).toNat + size w ≤ heap + 32768))
  | .seq a b => if a.asked.2 then (a.asked.1 ++ b.asked.1, b.asked.2) else (a.asked.1, false)
  | .unless t s => match (Stm.unless t s).asks with
    | some l => (l, true)
    | none => ([], false)
  | _ => ([], false)

/-- The least that the word at `x` is where the test holds. -/
def leastOf (x : Nat) : Test → Option Nat
  | ⟨.eq, a, .lit v⟩ => if a = at_ x then some v.toNat else none
  | ⟨.ge, a, .lit v⟩ => if a = at_ x then some v.toNat else none
  | ⟨.le, .lit v, b⟩ => if b = at_ x then some v.toNat else none
  | ⟨.lt, .lit v, b⟩ => if b = at_ x then some (v.toNat + 1) else none
  | _ => none

/-- The handler asks first that the word at `x` is `N` or more. -/
def Stm.atLeast (h : Stm) (x N : Nat) : Bool := h.asked.1.any fun l => l.all fun t => match leastOf x t with
  | some v => decide (N ≤ v)
  | none => false

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g g' : GuestMem}

theorem Found.refl (F : Flat g) : Found g g := ⟨[], fun _ h => (by cases h), .refl F⟩

theorem asked_first : ∀ {s : Stm} {g g' : GuestMem}, Flat g → s.eval S fs (n + 1) d g = .ok g' → (s.asked.2 = true → Found g g' ∧ Flat g') ∧ ∀ l ∈ s.asked.1, ∃ t ∈ l, ∃ m, Found g m ∧ t.val m = some true
  | .skip, g, _, F, h => by cases h; exact ⟨fun _ => ⟨.refl F, F⟩, fun _ h => (by cases h)⟩
  | .refuse _, _, _, _, h => by cases h
  | .seq a b, g, g', F, h => by
    obtain ⟨m, h1, h2⟩ := Res.bind_ok h
    obtain ⟨a1, a2⟩ := asked_first F h1
    unfold Stm.asked
    split
    · rename_i q
      obtain ⟨f, Fm⟩ := a1 q
      obtain ⟨b1, b2⟩ := asked_first Fm h2
      exact ⟨fun q => ⟨OrderFill.Found.trans f (b1 q).1, (b1 q).2⟩, fun l hl => (List.mem_append.1 hl).elim (a2 l) fun hl => by
        obtain ⟨t, ht, m', f', e⟩ := b2 l hl
        exact ⟨t, ht, m', OrderFill.Found.trans f f', e⟩⟩
    · exact ⟨fun q => (by cases q), a2⟩
  | .unless t s, g, g', F, h => by
    unfold Stm.asked
    split
    · rename_i l hl
      obtain ⟨rfl, k⟩ := asks_ok hl h
      exact ⟨fun _ => ⟨.refl F, F⟩, fun c hc => by obtain ⟨t, ht, e⟩ := k c hc; exact ⟨t, ht, _, .refl F, e⟩⟩
    · exact ⟨fun q => (by cases q), fun _ h => (by cases h)⟩
  | .st w (.lit p) o v, g, g', F, h => by
    refine ⟨fun q => ?_, fun _ h => (by cases h)⟩
    have q := of_decide_eq_true q
    have h := Res.of_ok h
    simp only [E.val, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    have K := store_keeps F h
    exact ⟨⟨_, fun w hw => by cases List.mem_singleton.1 hw; exact q, K⟩, K.flat⟩
  | .st _ (.ld ..) _ _, _, _, _, _ | .st _ (.bin ..) _ _, _, _, _, _ | .sys .., _, _, _, _ | .ask .., _, _, _, _ | .loop .., _, _, _, _ | .ite .., _, _, _, _ | .call _, _, _, _, _ | .raw _, _, _, _, _ =>
    ⟨fun q => (by cases q), fun _ h => (by cases h)⟩

/-- **It was given that many.** `x` is a word that the walk of the accounts left. -/
theorem atLeast_ok {h : Stm} (F : Flat g) (r : h.eval S fs (n + 1) d g = .ok g') {x N : Nat} (hx : heap ≤ x ∧ x + 8 ≤ heap + 288) (a : h.atLeast x N = true) : ∃ v, wd g x = some v ∧ N ≤ v.toNat := by
  obtain ⟨l, hl, a⟩ := List.any_eq_true.1 a
  obtain ⟨t, ht, m, f, e⟩ := (asked_first F r).2 l hl
  have a := List.all_eq_true.mp a t ht
  have cx : (UInt64.ofNat x).toNat = x := lit_toNat (by have : heap = 12884901888 := rfl; omega)
  have same : (at_ x).val m = wd g x := by
    rw [at_val]; exact f.load F (w := .b8) (.inr (by rw [cx]; exact hx))
  obtain ⟨u, v, hu, hv, k⟩ := Test.held e
  unfold leastOf at a
  split at a
  · rename_i y q
    split at q
    · split at q
      · rename_i e; cases q; subst e
        have uv : u = v := by simpa [evalJcc64] using k
        rw [same] at hu; subst uv; cases hv
        exact ⟨_, hu, of_decide_eq_true a⟩
      · cases q
    · split at q
      · rename_i e; cases q; subst e
        rw [same] at hu; cases hv
        exact ⟨u, hu, Nat.le_trans (of_decide_eq_true a) (by simpa [evalJcc64, UInt64.le_iff_toNat_le] using k)⟩
      · cases q
    · split at q
      · rename_i e; cases q; subst e
        rw [same] at hv; cases hu
        exact ⟨v, hv, Nat.le_trans (of_decide_eq_true a) (by simpa [evalJcc64, UInt64.le_iff_toNat_le] using k)⟩
      · cases q
    · split at q
      · rename_i e; cases q; subst e
        have lt : u.toNat < v.toNat := by simpa [evalJcc64, UInt64.lt_iff_toNat_lt] using k
        rw [same] at hv; cases hu
        refine ⟨v, hv, Nat.le_trans (of_decide_eq_true a) lt⟩
      · cases q
    · cases q
  · cases a
end

#assert_std_axioms asked_first atLeast_ok
end SolanaLift.Vault
