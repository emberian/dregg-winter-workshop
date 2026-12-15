import ActionCut

/-!
After the OrderRecovery build in ActionCut.lean, with the same LEAN_PATH:

    lean -R ../../docs/notes -o "$d/ActionCut.olean" ../../docs/notes/ActionCut.lean
    lean -R ../../docs/notes ../../docs/notes/BoundaryReuse.lean

The split_umem_handoff test passes 32 words and a replay seed to Bob.
A salted hash variant would pass a salt instead. We assume a checked
opening and abstract over the commitment and the receipt verifier. No
claim here permits reusing the Uniform opening coins in that test.
-/

namespace BoundaryReuse
open ActionCut

abbrev Word := BitVec 64
abbrev Image := Fin 32 → Word
abbrev Opening := Image × BitVec 256

/-- Bob's chosen XOR update in dsig-slab/src/twist/cutclaim.rs.
The authorized prover, unlike a public verifier, needs the image. -/
def branch (o : Opening) (delta : Word) : Image := fun i => o.1 i ^^^ delta

/-- Even one fixed delta requires the retained data plus any available
side information to distinguish all different images. -/
theorem image_required {T : Type} (retain : Opening → T) (delta : Word)
    (resume : T → Image) (ok : ∀ o, resume (retain o) = branch o delta)
    {o p : Opening} (same : retain o = retain p) : o.1 = p.1 := by
  have eq := (ok o).symm.trans ((congrArg resume same).trans (ok p))
  funext i
  exact (BitVec.xor_left_inj delta).mp (congrFun eq i)

/-- A key identifies the underlying exclusive resource across all branches.
Only the proof application can establish the correct key and effect. -/
inductive Request (E : Type) where
  | compute (effect : E)
  | consume (key : Nat) (effect : E)

abbrev Spent := Nat → Bool
variable {Root E S : Type}

/-- Host after initial authentication. The supplied verifier must check
the exact request against the pinned root, including authority for the
mode and key. All branches share one atomically updated spent map. -/
def host (pin : S → Root) (verify : Root → Request E → Bool) :
    Machine (S × Spent) Root (Request E) E where
  view s := pin s.1
  step s r := if verify (pin s.1) r then
    match r with
    | .compute e => some (s, e)
    | .consume k e =>
      if s.2 k then none else some ((s.1, fun j => decide (j = k) || s.2 j), e)
    else none

variable (pin : S → Root) (verify : Root → Request E → Bool)

/-- For receipt checking and effect application the verifier can drop
the opening. Exact.run_eq extends this to every finite adaptive client. -/
theorem verifier_cut :
    Exact (host pin verify) (host id verify) (Prod.map pin id) := by
  constructor
  · intro s; rfl
  · intro s r
    cases r with
    | compute e => cases h : verify (pin s.1) (.compute e) <;> simp [host, h]
    | consume k e =>
      cases h : verify (pin s.1) (.consume k e) <;> cases hk : s.2 k <;>
        simp [host, h, hk]

theorem pure_reuse (s : S × Spent) (e : E)
    (ok : verify (pin s.1) (.compute e) = true) :
    (host pin verify).step s (.compute e) = some (s, e) := by
  simp [host, ok]

theorem consume_iff (s : S × Spent) (k : Nat) (e : E) :
    ((host pin verify).step s (.consume k e)).isSome = true ↔
    verify (pin s.1) (.consume k e) = true ∧ s.2 k = false := by
  cases hv : verify (pin s.1) (.consume k e) <;> cases hk : s.2 k <;>
    simp [host, hv, hk]

/-- If any linear request is authorized, a snapshot pin alone cannot
replace access to current consumption state. -/
theorem pin_alone_insufficient (s : S) (k : Nat) (e : E)
    (ok : verify (pin s) (.consume k e) = true) :
    ¬ ∃ n : Machine Root Root (Request E) E,
      Exact (host pin verify) n (fun p => pin p.1) := by
  rintro ⟨n, h⟩
  have eq := h.enabled (s := (s, fun _ => false)) (t := (s, fun _ => true))
    rfl (.consume k e)
  simp [host, ok] at eq

/-- Once spent, the key remains spent across arbitrary retries, other
successful actions and any number of pure computations. -/
theorem stays_spent {X : Type} (p : Client Root (Request E) E X)
    (s : S × Spent) (k : Nat) (used : s.2 k = true) :
    (run (host pin verify) p s).1.2 k = true := by
  induction p generalizing s with
  | done => exact used
  | read next ih => exact ih _ s used
  | attempt a next ih =>
    rw [run]
    cases a with
    | compute e =>
      by_cases h : verify (pin s.1) (.compute e) = true
      · rw [pure_reuse pin verify s e h]; exact ih (some e) s used
      · have bad : (host pin verify).step s (.compute e) = none := by simp [host, h]
        rw [bad]; exact ih none s used
    | consume key e =>
      cases h : (host pin verify).step s (.consume key e) with
      | none => exact ih none s used
      | some pair =>
        apply ih (some pair.2) pair.1
        simp only [host] at h
        split at h <;> simp at h
        rw [← h.2]
        simp [used]

theorem no_second_effect {X : Type} (s t : S × Spent) (k : Nat) (e r e' : E)
    (paid : (host pin verify).step s (.consume k e) = some (t, r))
    (p : Client Root (Request E) E X) :
    (host pin verify).step (run (host pin verify) p t).1 (.consume k e') = none := by
  have used : t.2 k = true := by
    simp only [host] at paid
    split at paid <;> simp at paid
    rw [← paid.2.1]
    simp
  have still := stays_spent pin verify p t k used
  generalize (run (host pin verify) p t).1 = u at still ⊢
  simp [host, still]

end BoundaryReuse
