import ActionCut

/-!
The least information needed by a deterministic interface with finite clients.
This is a semantic lower bound. It gives neither a fast encoder nor a lower
bound on cryptographic proof bytes. Public state supplied on restart must be
fixed or included in the interface. Run docs/notes/check-recovery.sh.
-/
namespace ActionCut

variable {S T O A R : Type} (m : Machine S O A R)

/-- Compare only client-visible results. The hidden successor is not returned. -/
def indistinguishable (s t : S) : Prop :=
  ∀ (X : Type) (p : Client O A R X), (run m p s).2 = (run m p t).2

def behavior : Setoid S where
  r := indistinguishable m
  iseqv := ⟨fun _ _ _ => rfl, fun h X p => (h X p).symm,
    fun h i X p => (h X p).trans (i X p)⟩

abbrev Minimal := Quotient (behavior m)
def retain (s : S) : Minimal m := Quotient.mk _ s

private theorem step_respects {s t : S} (h : indistinguishable m s t) (a : A) :
    (m.step s a).map (Prod.map (retain m) id) =
    (m.step t a).map (Prod.map (retain m) id) := by
  have result := h (Option R) (.attempt a .done)
  simp only [run] at result
  cases hs : m.step s a <;> cases ht : m.step t a <;>
    rw [hs, ht] at result
  · contradiction
  · contradiction
  · rename_i x y
    have hr : x.2 = y.2 := Option.some.inj result
    have hsuc : indistinguishable m x.1 y.1 := by
      intro X p
      have k := h X (.attempt a (fun _ => p))
      simp only [run, hs, ht] at k
      exact k
    have he : retain m x.1 = retain m y.1 := Quotient.sound hsuc
    simp only [Option.map, Prod.map, he, hr]

def minimalMachine : Machine (Minimal m) O A R where
  view := Quotient.lift m.view (fun _ _ h => h O (.read .done))
  step s a := Quotient.lift (fun t => (m.step t a).map (Prod.map (retain m) id))
    (fun _ _ h => step_respects m h a) s

theorem minimal_exact : Exact m (minimalMachine m) (retain m) where
  observe _ := rfl
  act _ _ := rfl

/-- Any other exact restart representation must distinguish every pair
distinguished by this quotient. It may retain extra information. -/
theorem minimal_necessary {n : Machine T O A R} {keep : S → T}
    (h : Exact m n keep) {s t : S} (same : keep s = keep t) :
    retain m s = retain m t := by
  apply Quotient.sound
  show indistinguishable m s t
  intro X p
  have e := congrArg (run n p) same
  rw [h.run_eq, h.run_eq] at e
  have hresult := congrArg Prod.snd e
  exact hresult

end ActionCut
