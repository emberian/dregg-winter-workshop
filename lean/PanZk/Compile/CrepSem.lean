import PanZk.Pancake.Crep

/-! One-step equations for `Crep.evaluate` on the statements the compiler handles, and the
association-list facts about `lookup` and `insert` that the state relations need. -/

namespace PanZk.Compile

open PanZk.Pancake

theorem lookup_insert_self {β : Type} (k : Nat) (v : β) (l : List (Nat × β)) :
    lookup k (insert k v l) = some v := by
  induction l with
  | nil => simp [Pancake.insert, Pancake.lookup]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases h : k = k'
    · subst h; simp [Pancake.insert, Pancake.lookup]
    · have hb : (k == k') = false := by simpa using h
      simp [Pancake.insert, Pancake.lookup, hb, ih]

theorem lookup_insert_ne {β : Type} {k j : Nat} (h : j ≠ k) (v : β) (l : List (Nat × β)) :
    lookup j (insert k v l) = lookup j l := by
  induction l with
  | nil =>
    have hb : (j == k) = false := by simpa using h
    simp [Pancake.insert, Pancake.lookup, hb]
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    by_cases hk : k = k'
    · subst hk
      have hb : (j == k) = false := by simpa using h
      simp [Pancake.insert, Pancake.lookup, hb]
    · have hb : (k == k') = false := by simpa using hk
      by_cases hj : j = k'
      · subst hj; simp [Pancake.insert, Pancake.lookup, hb]
      · have hb' : (j == k') = false := by simpa using hj
        simp [Pancake.insert, Pancake.lookup, hb, hb', ih]

theorem fixClock_of_le {old new : CrepState} (h : new.clock ≤ old.clock) :
    Crep.fixClock old new = new := by
  cases new
  simp only [Crep.fixClock, CrepState.mk.injEq, true_and, and_true] at *
  omega

theorem evaluate_skip (s : CrepState) : Crep.evaluate .Skip s = .ok (none, s) := by
  rw [Crep.evaluate]

theorem evaluate_assign (v : Nat) (e : Crep.Exp) (s : CrepState) :
    Crep.evaluate (.Assign v e) s =
      match Crep.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
        match lookup v s.locals with
        | some _ => .ok (none, { s with locals := insert v value s.locals })
        | none => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases Crep.eval s e with
  | none => rfl
  | some value => cases lookup v s.locals <;> rfl

theorem evaluate_store (d e : Crep.Exp) (s : CrepState) :
    Crep.evaluate (.Store d e) s =
      match Crep.eval s d, Crep.eval s e with
      | some (.Word addr), some value =>
        match memStoreWord s.memaddrs s.memory addr value with
        | some memory => .ok (none, { s with memory := memory })
        | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases Crep.eval s d with
  | none => rfl
  | some a =>
    cases a with
    | Word addr =>
      cases Crep.eval s e with
      | none => rfl
      | some value => simp only; cases memStoreWord s.memaddrs s.memory addr value <;> rfl

theorem evaluate_seq (a b : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.Seq a b) s =
      match Crep.evaluate a s with
      | .error m => .error m
      | .ok (none, s1) => Crep.evaluate b (Crep.fixClock s s1)
      | .ok (some r, s1) => .ok (some r, Crep.fixClock s s1) := by
  rw [Crep.evaluate]
  cases h : Crep.evaluate a s with
  | error m => rfl
  | ok p =>
    obtain ⟨r, s1⟩ := p
    cases r <;> rfl

theorem evaluate_if (c : Crep.Exp) (t e : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.If c t e) s =
      match Crep.eval s c with
      | some (.Word value) => Crep.evaluate (if value != 0 then t else e) s
      | none => .ok (some .Error, s) := by
  rw [Crep.evaluate]
  cases h : Crep.eval s c with
  | none => rfl
  | some w => cases w; rfl

theorem evaluate_while (c : Crep.Exp) (b : Crep.Prog) (s : CrepState) :
    Crep.evaluate (.While c b) s =
      match Crep.eval s c with
      | none => .ok (some .Error, s)
      | some (.Word value) =>
        if value == 0 then .ok (none, s)
        else if s.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals s)
        else
          match Crep.evaluate b (Crep.decClock s) with
          | .error m => .error m
          | .ok (r, s1) =>
            match r with
            | some .Continue | none =>
              Crep.evaluate (.While c b) (Crep.fixClock (Crep.decClock s) s1)
            | some .Break => .ok (none, Crep.fixClock (Crep.decClock s) s1)
            | _ => .ok (r, Crep.fixClock (Crep.decClock s) s1) := by
  rw [Crep.evaluate]
  cases h : Crep.eval s c with
  | none => rfl
  | some w =>
    cases w with
    | Word value =>
      simp only
      split
      · rfl
      · split
        · rfl
        · cases hb : Crep.evaluate b (Crep.decClock s) with
          | error m => rfl
          | ok p =>
            obtain ⟨r, s1⟩ := p
            rfl

end PanZk.Compile
