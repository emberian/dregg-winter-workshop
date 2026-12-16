import DecisionInterface

/-!
After building DecisionInterface.lean per its instructions (add
-o "$d/DecisionInterface.olean"), use
LEAN_PATH="$d" lean +v4.37.0-rc2 -j2 BoundedMenu.lean

A single-coordinate boost menu already handles simultaneous adjustments
to every alternative, provided the largest difference is no greater than
the single-coordinate budget. Scores are integers with smaller-ID ties.
The alternative set must stay fixed.
-/
open Hfhss.BonsaiContinuation
open DecisionInterface
namespace BoundedMenu

variable {n : Nat} {H : Type}

def outranks (z : Scores n) (i j : Fin n) : Prop :=
  z j ≤ z i ∧ (z j = z i → i.val ≤ j.val)

def shift (s : Head n) (a : Scores n) : Scores n := fun i => s.z i + a i

def Spread (B : Nat) (a : Scores n) := ∀ i j, a i - a j ≤ B

theorem live {B : Nat} (s : Head n) (a : Scores n) (ok : Spread B a)
    (i : Fin n) (better : outranks (shift s a) i s.best) : threshold s i ≤ B := by
  have := ok i s.best
  have bound := s.valid i
  unfold outranks shift at better
  unfold threshold
  split <;> omega

theorem restricted {B : Nat} (s : Head n) (a : Scores n) (ok : Spread B a)
    (i : Fin n) :
    Wins (shift s a) i ↔ threshold s i ≤ B ∧
      ∀ j, threshold s j ≤ B → outranks (shift s a) i j := by
  constructor
  · intro h
    exact ⟨live s a ok i (h s.best),fun j _ => h j⟩
  rintro ⟨_,h⟩ j
  by_cases can : threshold s j ≤ B
  · exact h j can
  have loses : ¬ outranks (shift s a) j s.best := fun t => can (live s a ok j t)
  have top := h s.best (by rw [(best_iff s _).mpr rfl]; omega)
  unfold outranks at top loses
  omega

theorem transfer {B : Nat} {s t : Head n} (same : clipped B s = clipped B t)
    (a : Scores n) (ok : Spread B a) (i : Fin n) :
    Wins (shift s a) i → Wins (shift t a) i := by
  have sameGap (j : Fin n) (h : threshold s j ≤ B) : threshold s j = threshold t j := by
    have e := congrFun same j
    unfold clipped at e
    omega
  have active (j : Fin n) : threshold s j ≤ B ↔ threshold t j ≤ B := by
    have e := congrFun same j
    unfold clipped at e
    omega
  have zero := (best_iff s s.best).mpr rfl
  have eq := sameGap s.best (by omega)
  have winner : s.best = t.best := (best_iff t _).mp (eq.symm.trans zero)
  have offset (j : Fin n) (h : threshold s j ≤ B) :
      s.z s.best - s.z j = t.z t.best - t.z j := by
    have e := sameGap j h
    have hs := s.valid j
    have ht := t.valid j
    unfold threshold at e
    rw [winner] at e hs ⊢
    omega
  rw [restricted s a ok,restricted t a ok]
  rintro ⟨hi,h⟩
  refine ⟨(active i).mp hi,?_⟩
  intro j hj
  have hj' := (active j).mpr hj
  have comp := h j hj'
  have ei := offset i hi
  have ej := offset j hj'
  unfold outranks shift at comp ⊢
  omega

def test (low : Int) (B : Nat) (s : Head n) (q : Scores n × Fin n) : Prop :=
  (∀ i, low ≤ q.1 i ∧ q.1 i ≤ low + B) ∧ Wins (shift s q.1) q.2

/-- The minimal interface for a box is independent of its common offset.
Use low=0 for nonnegative boosts, low=−b and B=2b for signed boosts. -/
theorem box_label (low : Int) (B : Nat) (label : Head n → H) :
    Adequate label (test low B) ↔ ∀ s t, label s = label t → clipped B s = clipped B t := by
  constructor
  · intro ok
    apply (bounded_label B label).mp
    rw [adequate_iff] at ok ⊢
    rintro s t eq ⟨i,k⟩
    let a : Scores n := fun j => low + if j=i then (k.val:Int) else 0
    have inside (j) : low ≤ a j ∧ a j ≤ low + B := by
      unfold a
      split <;> omega
    have single (v : Head n) : test low B v (a,i) ↔ query B v (i,k) := by
      simp only [test, query, and_iff_right (show ∀ j, _ from inside)]
      have offset (j) : shift v a j = boost v i k.val j + low := by
        unfold shift a boost
        split <;> omega
      simp only [Wins,offset]
      exact forall_congr' fun j => by omega
    rw [← single s, ← single t]
    exact ok s t eq _
  · intro ok
    rw [adequate_iff]
    rintro s t eq ⟨a,i⟩
    have spread (h : ∀ i, low ≤ a i ∧ a i ≤ low + B) : Spread B a := by
      intro j k
      have := h j
      have h' := h k
      omega
    exact ⟨fun h => ⟨h.1,transfer (ok s t eq) a (spread h.1) i h.2⟩,
           fun h => ⟨h.1,transfer (ok s t eq).symm a (spread h.1) i h.2⟩⟩

#print axioms box_label
end BoundedMenu
