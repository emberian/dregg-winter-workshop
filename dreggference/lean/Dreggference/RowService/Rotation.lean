-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Liveness
/-!
A constructive scheduling rule for an honest relay. The head gets one
bounded dispatch decision. A job needing more work can rejoin at the tail.
An adaptive source may select any additional tail, subject to capacity.
The theorem bounds local turns, not validator inclusion or offers refused
before entering the queue.
-/
namespace Dreggference.RowService.Rotation
set_option autoImplicit false

/-- After the head leaves, allow requeue, newcomers, or both. New work
    cannot overtake admitted work. -/
def tick (cap : Nat) (queue arrivals : List Nat) :=
  (queue.drop 1 ++ arrivals).take cap

def iterate (cap : Nat) (env : Nat → List Nat → List Nat) (initial : List Nat) :
    Nat → List Nat
  | 0 => initial
  | n+1 =>
    let q := iterate cap env initial n
    tick cap q (env n q)

theorem capacity (cap : Nat) (env : Nat → List Nat → List Nat) (initial : List Nat)
    (h : initial.length ≤ cap) (n : Nat) :
    (iterate cap env initial n).length ≤ cap := by
  cases n with
  | zero => exact h
  | succ => simp [iterate,tick]; omega

/-- Exactly k earlier queue entries precede this dispatch. Duplicates
    elsewhere in the abstract arrival list cannot delay this occurrence. -/
theorem dispatch (cap : Nat) (env : Nat → List Nat → List Nat) (initial : List Nat)
    (n k : Nat) (ahead : k < cap) :
    (iterate cap env initial (n+k))[0]? = (iterate cap env initial n)[k]? ∨
    (iterate cap env initial n)[k]? = none := by
  suffices ∀ m i j id, i+j < cap → (iterate cap env initial m)[i+j]? = some id →
      (iterate cap env initial (m+j))[i]? = some id by
    cases hx : (iterate cap env initial n)[k]? with
    | none => exact Or.inr rfl
    | some id => exact Or.inl (this n 0 k id (by omega) (by simpa using hx))
  intro m i j
  induction j generalizing m i with
  | zero => simp
  | succ j ih =>
    intro id h hx
    rw [show m + (j+1) = m+1+j by omega]
    apply ih (m+1) i id (by omega)
    have len : i+j+1 < (iterate cap env initial m).length := by
      obtain ⟨_,_⟩ := List.getElem?_eq_some_iff.mp hx
      omega
    rw [iterate, tick, List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_drop]
    rw [show 1+(i+j) = i+(j+1) by omega]
    exact hx

theorem bounded_wait (cap : Nat) (env : Nat → List Nat → List Nat) (initial : List Nat)
    (ok : initial.length ≤ cap) (n id : Nat) (inQueue : id ∈ iterate cap env initial n) :
    ∃ k < cap, (iterate cap env initial (n+k)).head? = some id := by
  obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp inQueue
  have len := capacity cap env initial ok n
  have small : k < cap := by
    obtain ⟨_,_⟩ := List.getElem?_eq_some_iff.mp h
    omega
  refine ⟨k,small,?_⟩
  rw [List.head?_eq_getElem?]
  exact ((dispatch cap env initial n k small).resolve_right (by simp [h])).trans h

/-- An opportunity is not a landing. With the additional per-packet
    bound (including time spent waiting for the queue), admission implies
    completion, under exactly the same external premises as Liveness.run. -/
theorem deadline {cap turn landing now deadline n : Nat} {gaps : List Nat}
    (window : now + (n+1)*(cap*turn+landing) < deadline)
    (len : gaps.length = n+1)
    (progress : ∀ g ∈ gaps, ∃ turns ≤ cap, g ≤ turns * turn + landing) :
    Liveness.run deadline now (.openStage n) gaps = .settled := by
  apply (Liveness.admit_iff now deadline n (cap*turn+landing)).mp
    (by simpa [Liveness.admit] using window) gaps len
  intro g hg
  obtain ⟨t,ht,h⟩ := progress g hg
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right turn ht) landing)

end Dreggference.RowService.Rotation
