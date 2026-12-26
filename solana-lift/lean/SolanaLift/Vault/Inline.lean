-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Walk

/-!
# A statement with the functions that it calls written out

Handlers are run on symbols (`Sweep`) in one program, whose functions have their numbers. `Stm.inl` writes a statement of another program without the calls of functions that the first does not have at
that number. `inl_ok`: what a statement leaves, it leaves so too, in the first program. So a handler of any program that shares the functions which are run by themselves can be run on symbols.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-- `s` with what `call` says for each call. -/
def Stm.inlWith (call : Nat → Option Stm) : Stm → Option Stm
  | .seq a b => (a.inlWith call).bind fun x => (b.inlWith call).map (.seq x ·)
  | .unless t s => (s.inlWith call).map (.unless t ·)
  | .loop s t => (s.inlWith call).map (.loop · t)
  | .ite t a b => (a.inlWith call).bind fun x => (b.inlWith call).map (.ite t x ·)
  | .call f => call f
  | s => some s

/-- `s` with the bodies of all functions that `keep` does not hold of, at most `k` one in another; `none` where that is not enough. -/
def Stm.inl (keep : Nat → Bool) (fs : List Stm) : Nat → Stm → Option Stm
  | 0 => Stm.inlWith fun f => if keep f then some (.call f) else none
  | k + 1 => Stm.inlWith fun f => if keep f then some (.call f) else (fs[f]?).bind (Stm.inl keep fs k)

section
variable {keep : Nat → Bool} {fs : List Stm}
theorem inl_seq (k : Nat) (a b : Stm) : (Stm.seq a b).inl keep fs k = (a.inl keep fs k).bind fun x => (b.inl keep fs k).map (.seq x ·) := by cases k <;> rfl
theorem inl_unless (k : Nat) (t : Test) (s : Stm) : (Stm.unless t s).inl keep fs k = (s.inl keep fs k).map (.unless t ·) := by cases k <;> rfl
theorem inl_loop (k : Nat) (t : Test) (s : Stm) : (Stm.loop s t).inl keep fs k = (s.inl keep fs k).map (.loop · t) := by cases k <;> rfl
theorem inl_ite (k : Nat) (t : Test) (a b : Stm) : (Stm.ite t a b).inl keep fs k = (a.inl keep fs k).bind fun x => (b.inl keep fs k).map (.ite t x ·) := by cases k <;> rfl
theorem inl_none (f : Nat) : (Stm.call f).inl keep fs 0 = if keep f then some (.call f) else none := rfl
theorem inl_call (k f : Nat) : (Stm.call f).inl keep fs (k + 1) = if keep f then some (.call f) else (fs[f]?).bind (Stm.inl keep fs k) := rfl
end

section
variable {S : Runtime} {fs fs' : List Stm}

/-- More rounds and fewer calls behind come to the same end. -/
theorem eval_more : ∀ (n : Nat) {d d' : Nat} (s : Stm) {g g' : GuestMem}, d' ≤ d → s.eval S fs n d g = .ok g' → s.eval S fs (n + 1) d' g = .ok g' := by
  intro n
  induction n with
  | zero => intro d d' s g g' _ h; cases h
  | succ n again =>
    intro d d' s
    induction s with
    | skip | refuse _ | st _ _ _ _ | sys _ _ | ask _ _ _ | raw _ => intro g g' _ h; exact h
    | seq a b iha ihb =>
      intro g g' le h
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      show (a.eval S fs (n + 1 + 1) d' g).bind _ = _
      rw [iha le h1]; exact ihb le h2
    | «unless» t s ih =>
      intro g g' le h
      show (match t.val g with | none => Res.no | some true => .ok g | some false => s.eval S fs (n + 1 + 1) d' g) = _
      rcases unless_ok h with ⟨e, rfl⟩ | ⟨e, h⟩
      · rw [e]
      · rw [e]; exact ih le h
    | ite t a b iha ihb =>
      intro g g' le h
      change (match t.val g with | none => Res.no | some true => a.eval S fs (n + 1) d g | some false => b.eval S fs (n + 1) d g) = _ at h
      show (match t.val g with | none => Res.no | some true => a.eval S fs (n + 1 + 1) d' g | some false => b.eval S fs (n + 1 + 1) d' g) = _
      cases e : t.val g with
      | none => rw [e] at h; cases h
      | some q => cases q <;> rw [e] at h
                  · exact ihb le h
                  · exact iha le h
    | loop s t ih =>
      intro g g' le h
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      show (s.eval S fs (n + 1 + 1) d' g).bind _ = _
      rw [ih le h1]
      show (match t.val m with | none => Res.no | some true => (Stm.loop s t).eval S fs (n + 1) d' m | some false => .ok m) = _
      cases e : t.val m with
      | none => rw [e] at h2; cases h2
      | some q => cases q <;> rw [e] at h2
                  · exact h2
                  · exact again _ le h2
    | call f =>
      intro g g' le h
      change (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) g | none => Res.no else .no) = _ at h
      show (if d' < 63 then match fs[f]? with | some b => b.eval S fs (n + 1) (d' + 1) g | none => Res.no else .no) = _
      split at h
      · rw [ite_eq_left (by omega)]
        cases e : fs[f]? with
        | none => rw [e] at h; cases h
        | some b => rw [e] at h; exact again b (by omega) h
      · cases h

/-- The functions of which `keep` holds are the same in both programs, and call no others. -/
def Shares (keep : Nat → Bool) (fs fs' : List Stm) : Prop := ∀ f, keep f = true → ∀ b, fs[f]? = some b → fs'[f]? = some b ∧ b.inl keep fs 0 = some b

/-- **What a statement leaves, it leaves without the calls too.** -/
theorem inl_ok {keep : Nat → Bool} (sh : Shares keep fs fs') : ∀ (n k : Nat) {d d' : Nat} (s : Stm) {s' : Stm} {g g' : GuestMem}, s.inl keep fs k = some s' → d' ≤ d → s.eval S fs n d g = .ok g' →
    s'.eval S fs' n d' g = .ok g' := by
  intro n
  induction n with
  | zero => intro k d d' s s' g g' _ _ h; cases h
  | succ n again =>
    intro k d d' s
    induction s with
    | skip | refuse _ | st _ _ _ _ | sys _ _ | ask _ _ _ | raw _ => intro s' g g' c _ h; cases k <;> (cases c; exact h)
    | seq a b iha ihb =>
      intro s' g g' c le h
      simp only [inl_seq, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
      obtain ⟨x, hx, y, hy, rfl⟩ := c
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      show (x.eval S fs' (n + 1) d' g).bind _ = _
      rw [iha hx le h1]; exact ihb hy le h2
    | «unless» t s ih =>
      intro s' g g' c le h
      simp only [inl_unless, Option.map_eq_some_iff] at c
      obtain ⟨x, hx, rfl⟩ := c
      show (match t.val g with | none => Res.no | some true => .ok g | some false => x.eval S fs' (n + 1) d' g) = _
      rcases unless_ok h with ⟨e, rfl⟩ | ⟨e, h⟩
      · rw [e]
      · rw [e]; exact ih hx le h
    | ite t a b iha ihb =>
      intro s' g g' c le h
      simp only [inl_ite, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
      obtain ⟨x, hx, y, hy, rfl⟩ := c
      change (match t.val g with | none => Res.no | some true => a.eval S fs (n + 1) d g | some false => b.eval S fs (n + 1) d g) = _ at h
      show (match t.val g with | none => Res.no | some true => x.eval S fs' (n + 1) d' g | some false => y.eval S fs' (n + 1) d' g) = _
      cases e : t.val g with
      | none => rw [e] at h; cases h
      | some q => cases q <;> rw [e] at h
                  · exact ihb hy le h
                  · exact iha hx le h
    | loop s t ih =>
      intro s' g g' c le h
      have c0 := c
      simp only [inl_loop, Option.map_eq_some_iff] at c
      obtain ⟨x, hx, rfl⟩ := c
      obtain ⟨m, h1, h2⟩ := Res.bind_ok h
      show (x.eval S fs' (n + 1) d' g).bind _ = _
      rw [ih hx le h1]
      show (match t.val m with | none => Res.no | some true => (Stm.loop x t).eval S fs' n d' m | some false => .ok m) = _
      cases e : t.val m with
      | none => rw [e] at h2; cases h2
      | some q => cases q <;> rw [e] at h2
                  · exact h2
                  · exact again k _ c0 le h2
    | call f =>
      intro s' g g' c le h
      change (if d < 63 then match fs[f]? with | some b => b.eval S fs n (d + 1) g | none => Res.no else .no) = _ at h
      split at h
      · cases e : fs[f]? with
        | none => rw [e] at h; cases h
        | some b =>
          rw [e] at h
          have kept : keep f = true → (Stm.call f).eval S fs' (n + 1) d' g = .ok g' := fun hf => by
            obtain ⟨e', c'⟩ := sh f hf b e
            show (if d' < 63 then match fs'[f]? with | some b => b.eval S fs' n (d' + 1) g | none => Res.no else .no) = _
            rw [ite_eq_left (by omega), e']
            exact again 0 b c' (by omega) h
          cases k with
          | zero =>
            rw [inl_none] at c
            split at c
            · rename_i hf; cases c; exact kept hf
            · cases c
          | succ k =>
            simp only [inl_call, e, Option.bind_some] at c
            split at c
            · rename_i hf; cases c; exact kept hf
            · exact eval_more n _ (Nat.le_refl _) (again k b c (by omega) h)
      · cases h

/-- Of the functions `G` that is looked at. -/
theorem shares_of {G : List Nat} (h : (G.all fun f => match fs[f]? with | some b => decide (fs'[f]? = some b) && decide (b.inl G.contains fs 0 = some b) | none => true) = true) : Shares G.contains fs fs' :=
  fun f hf b e => by
    have := List.all_eq_true.mp h f (List.contains_iff_mem.1 hf)
    rw [e] at this
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
end

#assert_std_axioms eval_more inl_ok shares_of
end SolanaLift.Vault
