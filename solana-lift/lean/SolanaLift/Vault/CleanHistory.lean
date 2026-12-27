-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanLife
import SolanaLift.Vault.CleanTag
import SolanaLift.Vault.CleanCarry
import SolanaLift.Vault.CleanVk
import SolanaLift.Vault.CleanPosts

/-!
# The accounts of a run of the seven-instruction vault

A `Transition` relates a particular run's worlds through the account table
that the program walked. A settlement's receipt comes from the world before
the run. Its new root is in the world after the run. The histories below
list the most recent transaction first, as does `Vault.Life`.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Crossing Life
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

/-- Four words at a data offset in an account of the world. -/
def wordsAt (a : Acc) (o : Nat) : List UInt64 := rootWords a.g a.a o

theorem wordsAt_like {x y : Acc} (same : x.Like y) {o : Nat} (size : o + 32 ≤ x.len) :
    wordsAt y o = wordsAt x o := by
  unfold wordsAt rootWords
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have eq := same.data (o + 8*j) (by omega)
  unfold Acc.w dw at eq
  rw [← Nat.add_assoc aData o] at eq
  rw [eq]

/-- A singleton checks the decider field directly. For a set, the pin in Transition binds
the actual owner and circuit to the stored root. Both roots
are read from the same receipt, including on an outbox creation. -/
structure Settlement (I : Dg) (r : Past_) (vault receipt : Dg) : Prop where
  owned : (r.before vault).own I
  live : (r.before vault).w 0 ≠ some 0
  length : (r.before vault).len = vaultV3Len
  lengthAfter : (r.after vault).len = vaultV3Len
  size : receiptMinLen ≤ (r.before receipt).len
  checked : (r.before receipt).w 0 = some 2
  owner : ∀ u, Walks r.runtime r.input u → (wd u lenAt).getD 0 < UInt64.ofNat vkPathLen → ∀ j, j < 4 → (r.before receipt).hw (aOwner + 8*j) =
    (r.before vault).w (v3Decider + 8*j)
  pre : wordsAt (r.before receipt) 168 = wordsAt (r.before vault) v3StateRoot
  post : wordsAt (r.after vault) v3StateRoot = wordsAt (r.before receipt) 200
  changed : wordsAt (r.before vault) v3StateRoot ≠ wordsAt (r.after vault) v3StateRoot

/-- Between runs, fee changes or other actions preserving the vault's
data cannot make the same receipt usable again. -/
theorem Settlement.no_replay {r r' : Past_} {I v a b : Dg}
    (h : Settlement I r v a) (next : Settlement I r' v b) (kept : (r.after v).Like (r'.before v)) :
    wordsAt (r'.before b) 168 ≠ wordsAt (r.before a) 168 := by
  rw [next.pre, h.pre, wordsAt_like kept (by rw [h.lengthAfter]; decide)]
  exact Ne.symm h.changed

section
variable {day : Runtime} {K : List UInt8 → Nat → UInt64} {I : Dg} {Vs : Dg → Prop}
  {Q : Asked} {r : Past_} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

theorem settlement_of_turn (F : Flat r.input) (walk : Walks r.runtime r.input g)
    (t : Turn day r.runtime K I Vs Q r.before r.after g m 7 A D l)
    (own : (r.before (keyOf_ g A 1)).own I)
    (live : (r.before (keyOf_ g A 1)).w 0 ≠ some 0)
    (h : SettledRoots g m A) : Settlement I r (keyOf_ g A 1) (keyOf_ g A 2) := by
  have v := (t.given_ 1 (by decide)).1
  have a := (t.given_ 2 (by decide)).1
  have lv := v.len_.symm.trans h.vaultLen
  have la := Nat.le_trans h.receiptLen (Nat.le_of_eq a.len_)
  have v0 := wordsAt_like v (o := v3StateRoot) (by rw [lv]; decide)
  have a0 := wordsAt_like a (o := 168) (Nat.le_trans (by decide : 168 + 32 ≤ receiptMinLen) la)
  have a1 := wordsAt_like a (o := 200) (Nat.le_trans (by decide : 200 + 32 ≤ receiptMinLen) la)
  refine ⟨own, live, lv, ?_, la, ?_, fun u w short j hj => ?_, a0.symm.trans (h.matched.trans v0), ?_, ?_⟩
  · rw [t.after 1 (by decide)]; exact h.vaultLenAfter
  · rw [← a.data 0 (Nat.le_trans (by decide : 0 + 8 ≤ receiptMinLen) la)]
    exact h.status
  · rw [← a.owner j hj, ← v.data (v3Decider + 8*j) (by rw [lv]; unfold v3Decider vaultV3Len; omega)]
    unfold Acc.w dw
    rw [← Nat.add_assoc aData v3Decider]
    obtain ⟨_, _, _, run, _, k, _⟩ := walk
    obtain ⟨_, _, _, run', _, k', _⟩ := w
    cases Stm.eval_one run run'
    obtain ⟨_, _, _, _, _, before, _⟩ := walked F run
    rw [k'.wd before.flat (p := lenAt) (by decide) (by decide),
      ← k.wd before.flat (p := lenAt) (by decide) (by decide)] at short
    exact h.owner short j hj
  · rw [t.after 1 (by decide)]
    exact h.stored.trans a1
  · rw [t.after 1 (by decide), ← v0]
    exact h.no_replay.2

/-- The host supplies `Tidy'`. The remaining assumptions restrict the heap
words a CPI and a read of return data can change. -/
def Framed (S : Runtime) : Prop := Tidy' S → Frames S

/-- The output memory in the custody observations is precisely the memory
written back to the accounts by the runtime. -/
def Transition (day : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked)
    (I : Dg) (Vs : Dg → Prop) (r : Past_) : Prop :=
  ∃ g m c A L D l op, Walks r.runtime r.input g ∧ Began r.input g c A L D l ∧
    wd g tagAt = some (.ofNat op) ∧ op ∈ [1, 2, 3, 4, 5, 6, 7] ∧ c ∈ accountCounts op ∧
    Turn day r.runtime K I Vs Q r.before r.after g m c A D l ∧
    Dispatched r.runtime g m op ∧ Custody r.runtime g m op ∧ FinalWrites m op (A 1) ∧
    (op = opSettle → SettledRoots g m A ∧
      ApprovedKey K g A ∧
      Settlement I r (keyOf_ g A 1) (keyOf_ g A 2))

theorem transition_of_run {out : Assembled} {h : SyscallHandler} {vm v : VmState} {k slot : Nat}
    {W W' : World} {S : Runtime} (built : build = .ok out)
    (host : Host day S K I h slot) (frames : Framed S)
    (V : Entry vm) (F : Flat vm.mem) (run : Accepts out.prog h k vm v)
    (turn : ∀ {g : GuestMem} {c D l : Nat} {A L : Nat → Nat}, Walks S vm.mem g →
      Began vm.mem g c A L D l → Turn day S K I Vs Q W W' g v.mem c A D l) :
    Transition day K Q I Vs ⟨W, W', slot, S, vm.mem⟩ := by
  obtain ⟨g, c, A, L, D, l, op, m, walk, B, tag, dispatch, act, fin⟩ :=
    accepted_custody built host.answers V F run
  have last := fin ((dispatch.tag B (frames host.tidy) (dispatch.count B)).trans tag)
  have t := turn walk B
  rw [last] at t
  refine ⟨g, m, c, A, L, D, l, op, walk, B, tag, ?_, dispatch.counts B, t, dispatch, act, dispatch.final_writes B (frames host.tidy), ?_⟩
  · cases dispatch <;> decide
  intro eq
  subst op
  obtain ⟨owned, _, live⟩ := settlement_owned host.tidy.tidy B t dispatch
  cases dispatch with
  | settle e =>
    obtain ⟨rfl, roots⟩ := settled_roots host.tidy host.system B e
    exact ⟨roots, settled_vk host.tidy.tidy host.hashes B e,
      settlement_of_turn (r := ⟨W, W', slot, S, vm.mem⟩) F walk t owned live roots⟩

/-- The later settlement checked that the account belongs to the program
and bears the vault magic. This excludes zeroed allocations made between
the calls and gives the carry needed by the guest-memory replay result. -/
theorem no_adjacent_replay {out : Assembled} {runs front back : List Past_} {now : Nat} {W : World}
    (life : Vault.Life day K Q I Vs out runs now W)
    {newer older : Past_} (adj : runs = front ++ newer :: older :: back)
    {v a b : Dg} (first : Settlement I older v a) (second : Settlement I newer v b) :
    wordsAt (newer.before b) 168 ≠ wordsAt (older.before a) 168 :=
  first.no_replay second (carry life adj second.owned (by rw [second.length]; decide) second.live)

/-- A history of transitions, including slot order through intervening
transactions that did not invoke this program. -/
structure History (day : Runtime) (K : List UInt8 → Nat → UInt64) (Q : Asked)
    (I : Dg) (Vs : Dg → Prop) (runs : List Past_) (now : Nat) : Prop where
  steps : ∀ x ∈ runs, Transition day K Q I Vs x
  ordered : runs.Pairwise (fun x y => y.slot ≤ x.slot)
  past : ∀ x ∈ runs, x.slot ≤ now

theorem history_of_life {out : Assembled} {runs : List Past_} {now : Nat} {W : World}
    (built : build = .ok out) (life : Vault.Life day K Q I Vs out runs now W)
    (frames : ∀ x ∈ runs, Framed x.runtime) : History day K Q I Vs runs now := by
  induction life with
  | deployed => exact ⟨by simp, .nil, by simp⟩
  | other _ on _ _ _ _ ih =>
    have prev := ih frames
    exact ⟨prev.steps, prev.ordered, fun x hx => Nat.le_trans (prev.past x hx) on⟩
  | ran _ on host V F run turn _ ih =>
    have prev := ih fun x hx => frames x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun x hx => Nat.le_trans (prev.past x hx) on, prev.ordered⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact transition_of_run built host (frames _ List.mem_cons_self) V F run turn
      · exact prev.steps x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact Nat.le_trans (prev.past _ hx) on

end

#assert_std_axioms wordsAt_like Settlement.no_replay settlement_of_turn transition_of_run history_of_life no_adjacent_replay
end SolanaLift.Vault.Clean
