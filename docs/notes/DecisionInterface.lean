import BonsaiContinuation
import OpenMarket

/-!
From the repository root:

    d=$(mktemp -d)
    (cd hfhss/lean && lean +v4.37.0-rc2 -j2 -R Hfhss -o "$d/BonsaiContinuation.olean" Hfhss/BonsaiContinuation.lean)
    cd docs/notes
    lean +v4.37.0-rc2 -j2 -o "$d/OpenMarket.olean" OpenMarket.lean
    LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 DecisionInterface.lean

Two applications of the same criterion for forgetting a wire. A label
is the only retained state. These are semantic results about which answers
are possible, not cryptographic privacy, costs of encoding or a model of
how a real-valued network produces certified integer scores.
-/
namespace DecisionInterface
open Hfhss.BonsaiContinuation
open OpenMarket

variable {P H : Type}

/-- Our observation of a component is whether it can complete a particular
counterparty's flows within a budget. This allows compulsory bundle tests. -/
def settle (a : Market P) (test : Market P × Int) : Prop :=
  Within (pool a test.1) zero test.2

theorem market_label (label : Market P → H) :
    Adequate label settle ↔
    ∀ a b, label a = label b → Refines a b ∧ Refines b a := by
  rw [adequate_iff]
  constructor
  · intro h a b eq
    exact ⟨(closed_tests b a).mpr fun c k => (h a b eq (c,k)).mpr,
           (closed_tests a b).mpr fun c k => (h a b eq (c,k)).mp⟩
  · rintro h a b eq ⟨c,k⟩
    exact ⟨(closed_tests a b).mp (h a b eq).2 c k,
           (closed_tests b a).mp (h a b eq).1 c k⟩

variable {n : Nat}
abbrev Scores (n : Nat) := Fin n → Int

/-- Greedy selection, ties favoring the smaller ID. -/
def Wins (z : Scores n) (i : Fin n) : Prop :=
  ∀ j, z j ≤ z i ∧ (z j = z i → i.val ≤ j.val)

structure Head (n : Nat) where
  z : Scores n
  best : Fin n
  valid : Wins z best

def boost (s : Head n) (i : Fin n) (k : Nat) : Scores n :=
  fun j => if j = i then s.z j + k else s.z j

/-- Least nonnegative integer boost that would make i the winner. -/
def threshold (s : Head n) (i : Fin n) : Nat :=
  (s.z s.best - s.z i).toNat + if s.best.val < i.val then 1 else 0

theorem crosses (s : Head n) (i : Fin n) (k : Nat) :
    Wins (boost s i k) i ↔ threshold s i ≤ k := by
  have hi := s.valid i
  unfold threshold
  constructor
  · intro h
    have h' := h s.best
    by_cases e : s.best = i
    · subst i; simp
    · simp [boost, e] at h'
      split <;> omega
  · intro h j
    have hj := s.valid j
    by_cases he : j = i
    · subst j; simp
    · simp [boost, he]
      split at h <;> omega

theorem stays (s : Head n) (i : Fin n) (k : Nat) (h : k < threshold s i) :
    Wins (boost s i k) s.best := by
  have hi := s.valid i
  unfold threshold at h
  have ne : s.best ≠ i := by intro e; subst i; simp at h
  intro j
  have hj := s.valid j
  by_cases e : j = i
  · subst j
    simp [boost, ne]
    split at h <;> omega
  · simpa [boost, ne, e] using hj

/-- Whether the selected challenger wins determines the entire output:
the only alternative is the old winner. A zero boost identifies that winner. -/
def query (B : Nat) (s : Head n) (q : Fin n × Fin (B+1)) :=
  Wins (boost s q.1 q.2.val) q.1

def clipped (B : Nat) (s : Head n) : Fin n → Nat :=
  fun i => min (threshold s i) (B+1)

theorem bounded_label (B : Nat) (label : Head n → H) :
    Adequate label (query B) ↔
    ∀ s t, label s = label t → clipped B s = clipped B t := by
  rw [adequate_iff]
  constructor
  · intro agree s t eq
    funext i
    have same (k : Nat) (hk : k ≤ B) : threshold s i ≤ k ↔ threshold t i ≤ k := by
      rw [← crosses, ← crosses]
      exact agree _ _ eq (i, ⟨k, by omega⟩)
    simp only [clipped]
    by_cases a : threshold s i ≤ B
    · have := same (threshold s i) a
      have b := same (threshold t i) (by omega)
      omega
    · have := same B (by omega)
      omega
  · rintro h s t eq ⟨i,k⟩
    have same := congrFun (h s t eq) i
    simp only [clipped] at same
    simp only [query, crosses]
    omega

theorem best_iff (s : Head n) (i : Fin n) : threshold s i = 0 ↔ i = s.best := by
  constructor
  · intro h
    have hi := s.valid i
    have hz := (crosses s i 0).mpr (by omega) s.best
    by_cases e : s.best = i
    · exact e.symm
    · simp [boost, e] at hz; omega
  · rintro rfl
    simp [threshold]

def answer (s : Head n) (i : Fin n) (k : Nat) : Fin n :=
  if threshold s i ≤ k then i else s.best

theorem answer_correct (s : Head n) (i : Fin n) (k : Nat) :
    Wins (boost s i k) (answer s i k) := by
  unfold answer
  split
  · exact (crosses s i k).mpr ‹_›
  · exact stays s i k (by omega)

def menu (B : Nat) (s : Head n) : Fin n → Fin (B+1) → Fin n :=
  fun i k => answer s i k.val

/-- Asking for the actual token ID gives exactly the same criterion. -/
theorem menu_label (B : Nat) (label : Head n → H) :
    Adequate label (observe (menu B)) ↔
    ∀ s t, label s = label t → clipped B s = clipped B t := by
  rw [observe_iff, ← bounded_label, adequate_iff]
  have test (s : Head n) (i : Fin n) (k : Fin (B+1)) :
      query B s (i,k) ↔ menu B s i k = i := by
    simp only [query, crosses, menu, answer]
    split
    · simp [*]
    · have : i ≠ s.best := fun eq => by
        have := (best_iff s i).mpr eq
        omega
      simp [*, Ne.symm this]
  constructor
  · rintro h s t eq ⟨i,k⟩
    rw [test, test, h s t eq]
  · intro agree s t eq
    have best : s.best = t.best := by
      have h := agree s t eq (s.best, ⟨0, by omega⟩)
      simp only [query, crosses, Nat.le_zero, best_iff] at h
      exact h.mp trivial
    funext i k
    have h := agree s t eq (i,k)
    simp only [query, crosses] at h
    simp only [menu, answer, h, best]

/-- If every finite budget is supported, the residual freedom is exactly
one common additive offset. No assumption that the label is linear. -/
theorem all_boosts (label : Head n → H) :
    (∀ B, Adequate label (query B)) ↔
    ∀ s t, label s = label t → ∃ a : Int, ∀ i, t.z i = s.z i + a := by
  simp only [bounded_label]
  constructor
  · intro h s t eq
    have equal (i : Fin n) : threshold s i = threshold t i := by
      have e := congrFun (h (threshold s i + threshold t i) s t eq) i
      unfold clipped at e
      omega
    have best : s.best = t.best := (best_iff t _).mp
      ((equal s.best).symm.trans ((best_iff s _).mpr rfl))
    refine ⟨t.z t.best - s.z s.best, ?_⟩
    intro i
    have e := equal i
    have hs := s.valid i
    have ht := t.valid i
    unfold threshold at e
    rw [best] at e hs ⊢
    omega
  · intro h B s t eq
    obtain ⟨a, offset⟩ := h s t eq
    have hs := s.valid t.best
    have ht := t.valid s.best
    have best : s.best = t.best := by
      rw [offset, offset] at ht
      omega
    funext i
    simp only [clipped, threshold, best, offset]
    omega

/-- One additional absolute score fixes the remaining common offset.
The inference and evidence observations must refer to the same head. -/
theorem anchored (label : Head n → H) (anchor : Fin n)
    (ok : ∀ B, Adequate label (observe (fun s => (menu B s, s.z anchor))))
    {s t : Head n} (same : label s = label t) : s.z = t.z := by
  have both := fun B =>
    (with_evidence label (menu B) (fun s => s.z anchor)).mp (ok B)
  have complete (B : Nat) : Adequate label (query B) :=
    (bounded_label B label).mpr ((menu_label B label).mp (both B).1)
  obtain ⟨a, offset⟩ := (all_boosts label).mp complete s t same
  have e : s.z anchor = t.z anchor :=
    (observe_iff _ _).mp (both 0).2 s t same
  have ha := offset anchor
  funext i
  rw [offset i]
  omega

-- Same base winner. With budget one these two heads are interchangeable.
-- At budget two, boosting token 1 changes exactly one of the answers.
private def head3 (second : Int) (h : second ≤ 9) : Head 3 where
  z := fun i => if i.val = 0 then 10 else if i.val = 1 then second else 1
  best := ⟨0, by decide⟩
  valid := by
    intro j
    dsimp
    split <;> simp <;> split <;> omega

private def a := head3 9 (by decide)
private def b := head3 7 (by decide)

example : clipped 1 a = clipped 1 b := by
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

#guard answer a 1 2 = 1 ∧ answer b 1 2 = 0

end DecisionInterface
