-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Shapes

/-!
# The instructions that read a vault and leave it

The committee's hand-over writes the vault's committee, which the port does not have. What a batch took in and paid is told to its check, and the check is found whole: both write the check. An order that
expires has a record made. For each, whoever sends it with whatever accounts, twice the same or not, the vault's account is the port that it was.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life Settle SealedQueue Crossing

set_option autoImplicit false

/-- `n` bytes of the heap at `p`. -/
def heapAt (p n : Nat) : Span := ⟨0, p - heap, some n⟩

/-- The loops over the signatures write the words that they count with. -/
def handOffJ : List Join := handOff.loops.map fun s => { stm := s, outs := [heapAt wI 48] }

/-- The loops over the keys that a vault settles by. -/
def checkSettleJ : List Join := checkSettle.loops.map fun s => { stm := s, outs := [heapAt yI 8, heapAt yFound 8] }

/-- The branches of a statement, but for checks. -/
def _root_.SolanaLift.Vault.Stm.branches : Stm → List Stm
  | .seq a b => a.branches ++ b.branches
  | .unless t s => if (Stm.unless t s).asks.isSome then [] else [.unless t s]
  | .loop s _ => s.branches
  | _ => []

/-- One flow after another, an entry or an exit, and in it one level of the exits' tree after another. The check is account 2, or the first of its kind. -/
def flowsJ (r : Nat) : List Join :=
  (flows.loops.take 1 ++ flow.branches).map (fun s => { stm := s, outs := [heapAt slices 192, heapAt lanes 448, heapAt names 32, heapAt yI 24, heapAt yFound 168, ⟨r, cw 1, some (8 * (checkWords - 1))⟩] }) ++
  (flows.loops.drop 1).map fun s => { stm := s, outs := [heapAt slices 192, heapAt yI 8, heapAt yFound 40], names := [(0, yI - heap)] }

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} {P : Port} {rent : Nat}

/-- The number of the accounts that a handler asks first. -/
def counts_first (h : Stm) (N : Nat) : Bool := match h with
  | .seq (.unless t (.refuse _)) _ => decide (t = Kit.eq (at_ countAt) (lit N) ∧ N < 2 ^ 64)
  | _ => false

theorem count_is {h : Stm} {N : Nat} (e : counts_first h N = true) (B : Began g0 g c A L D l) (r : h.eval S statements (n + 1) d g = .ok g') : c = N := by
  unfold counts_first at e
  split at e
  · obtain ⟨rfl, lt⟩ := of_decide_eq_true e
    obtain ⟨m, h1, -⟩ := Res.bind_ok r
    obtain ⟨x, e1, e2⟩ := eq_held (must_ok h1).1
    rw [at_val, B.walked.count] at e1; cases e1
    have few := B.walked.few
    have e := congrArg UInt64.toNat (Option.some.inj e2)
    rw [lit_toNat lt, lit_toNat (n := c) (by omega)] at e; exact e.symm
  · cases e

theorem hand_off_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (r : handOff.eval S statements (n + 1) d g = .ok g') (hV : Held P rent g (A 0)) : Held P rent g' (A 0) ∧ TagSame g g' := by
  obtain rfl := count_is (N := 2) (by decide +kernel) B r
  exact leaves_port T Y B (J := fun _ => handOffJ) (n := 2000) (i := 0) (by decide) (by decide +kernel) r hV

/-- With or without claims. The account that has them is only read. -/
theorem check_settle_runs : sweepsOf [0, 1, 2] (fun _ => checkSettleJ) checkSettle 2000 (fun who o => untouches o.at_ (who 1 + 1)) = true := by decide +kernel

/-- It has three accounts at least. -/
theorem check_settle_three (B : Began g0 g c A L D l) (r : checkSettle.eval S statements (n + 1) d g = .ok g') : 3 ≤ c := by
  have few := B.walked.few
  obtain ⟨m, h1, -⟩ := Res.bind_ok r
  obtain ⟨t, ht, e⟩ := need_held h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have go : ∀ {N : Nat}, 3 ≤ N → N < 2 ^ 64 → (Kit.eq (at_ countAt) (lit N)).val g = some true → 3 ≤ c := fun {N} h3 hN e => by
    obtain ⟨x, e1, e2⟩ := eq_held e
    rw [at_val, B.walked.count] at e1; cases e1
    have e := congrArg UInt64.toNat (Option.some.inj e2)
    rw [lit_toNat hN, lit_toNat (n := c) (by omega)] at e; omega
  rcases ht with rfl | rfl
  · exact go (N := 3) (by decide) (by decide) e
  · exact go (N := 4) (by decide) (by decide) e

theorem check_settle_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (r : checkSettle.eval S statements (n + 1) d g = .ok g') (hV : Held P rent g (A 1)) : Held P rent g' (A 1) ∧ TagSame g g' := by
  have few := B.walked.few
  have c3 := check_settle_three B r
  have lt : ∀ i ∈ [0, 1, 2], i < c := fun i hi => by have : ∀ i ∈ [0, 1, 2], i < 3 := by decide
                                                     have := this i hi; omega
  obtain ⟨who, o, ε, q, says, eb, -, e0, K, -, -⟩ := sweepsOf_ok T Y B (by decide) lt check_settle_runs r
  obtain ⟨f1, f2, f3⟩ := q.first 1 (by decide)
  have := lt _ f1
  rw [f3] at hV ⊢
  exact untouched K eb e0 (i := who 1) (by omega) (mem_regionsOf.2 (.inl rfl)) (mem_regionsOf.2 (.inr (.inr (.inr ⟨who 1, f1, f2, rfl⟩)))) says hV

theorem expire_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (r : OrderFill.expire.eval S statements (n + 1) d g = .ok g') (hV : Held P rent g (A 1)) : Held P rent g' (A 1) ∧ TagSame g g' := by
  obtain rfl : c = 4 := by
    obtain ⟨m, h1, -⟩ := Res.bind_ok r
    exact count_is (N := 4) (by decide +kernel) B h1
  exact leaves_port T Y B (J := fun _ => []) (n := 2000) (i := 1) (by decide) (by decide +kernel) r hV

theorem flows_leaves (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l) (r : flows.eval S statements (n + 1) d g = .ok g') (hV : Held P rent g (A 1)) : Held P rent g' (A 1) ∧ TagSame g g' := by
  obtain rfl := count_is (N := 3) (by decide +kernel) B r
  exact leaves_port T Y B (J := fun who => flowsJ (who 2 + 1)) (n := 2000) (i := 1) (by decide) (by decide +kernel) r hV
end

#assert_std_axioms hand_off_leaves check_settle_leaves expire_leaves flows_leaves
end SolanaLift.Vault
