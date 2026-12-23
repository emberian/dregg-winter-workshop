-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Ends

/-!
# Whatever anybody sends

The instructions of the deployed program are its table, `handlers`: `vault_ran` says that a success of the file is one of them, so there is no other thing that a transaction can have the program do.
`vaultAt` says for each which of its accounts is the vault, and `the_table_is_whole` that none is left out: with a handler added to the program and not here, this file does not check.

* `Refines`: a handler that goes through leaves the vault's account a port of the model that one instruction of the model leads to (`Acts`), or the one it was.
* `any_run_is_the_models`: when every handler with a vault refines, so does the file, whoever sent what.
* `Lives`: the life of a vault's account on Solana. It is opened; then runs of the file, by anybody, and whatever else happens there, which leaves its data and takes no lamports of it, for only the
  program that owns an account does either (`Svm.SlotBank.commit_changed`).
* `whatever_anybody_sends`: at each moment of such a life the account is a port that the model's instructions led to (`Since`). So what `Boundary` proves of those holds of it: solvency, that nothing is
  paid twice, and that an entry is taken or returned in time.

`Refines` is a premise for each handler until its proof is here in this form; the list of those is `owed`, computed from the table.

`Lives` has two premises that nobody proves here. `Lives.other`: what the runtime does to an account that is not run on. And, in `Lives.ran`, `asks`: what a handler takes for granted of the other accounts
it is given, that a record of this program is the port's. The stronger the `asks` that a handler's proof needs, the fewer lives this is about, so what has to be shown of it is that the program's own
writes, and the addresses that it asks for, bring it about.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## The table -/

/-- Which account the vault is, for each instruction; none where it takes none. -/
def vaultAt : List (Nat × Option Nat) := [
  (Life.opOpen, some 1), (Life.opDeposit, some 1), (Settle.opSettle, some 1), (Life.opClaim, some 0), (Life.opHandOff, some 0),
  (Settle.opCheckClose, none), (Settle.opFlows, some 1), (Settle.opCheckSettle, some 1),
  (Life.opFreeze, some 0), (Life.opReclaim, some 0), (Life.opEscape, some 1), (Life.opDepositClose, some 0), (Life.opPost, some 1), (Settle.opTakeCheck, none),
  (OrderFill.opFill, some 1), (OrderFill.opExpire, some 1), (SealedQueue.opSeal, some 1), (SealedQueue.opResolve, some 0),
  (Crossing.opTake, some 4), (Crossing.opSeal, some 3), (Crossing.opLand, some 1), (Crossing.opBack, none), (Crossing.opEscape, some 1), (Crossing.opReclaim, some 0)]

/-- **Every instruction of the program is there, and no other.** -/
theorem the_table_is_whole : vaultAt.map (·.1) = handlers.map (·.1) := by decide

/-! ## One instruction -/

section
variable {M : Type} (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (S : Runtime)

/-- What a handler may ask of the accounts beside the vault: that the records of this program are what it wrote. `P` is the port, `g` the memory, `c` the number of the accounts at `A`, and the
instruction's data and the program's address are at `D` and `D + l`. -/
abbrev Asks := Port → GuestMem → Nat → (Nat → Nat) → Nat → Nat → Prop

/-- The runtime tells no other slot than this one. -/
def Tells (S : Runtime) (now : Nat) : Prop := ∀ t, Clock S t → t = now

/-- **The handler is the model's**: it goes through, from accounts as the runtime gives them, the vault being the port `P`; then the vault's account is a port after it, to which one instruction of the model
leads from `P` in the slot that the runtime told, or `P`. -/
def Refines (asks : Asks) (i : Nat) (s : Stm) : Prop :=
  ∀ {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}, Began g0 g c A L D l → s.eval S statements (n + 1) 1 g = .ok g' → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent g (A i) →
    Kept' P.v → asks P g c A D l → (∃ P' ps, (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent g' (A i)) ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t

/-- The instructions that have a vault which was open before: all with a vault but `OPEN`. -/
def onVault : List (Nat × Nat) := vaultAt.filterMap fun (op, i) => if op = Life.opOpen then none else i.map (op, ·)

theorem onVault_there : ∀ x ∈ onVault, ∃ s, (x.1, s) ∈ handlers := by
  have : onVault.all (fun x => (handlers.map (·.1)).contains x.1) = true := by decide
  intro x hx
  have := List.all_eq_true.mp this x hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
  exact ⟨y.2, by rw [← e]; exact hy⟩

variable {H Q N vault S}

/-- **Whatever is sent.** A run of the deployed file that ends with success, from whatever input, was of one of its instructions; and if that has a vault that is the port `P`, the vault's account is a port
that one instruction of the model leads to, or `P`. -/
theorem any_run_is_the_models {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {vm v : VmState} (V : Entry vm) (F : Flat vm.mem) {k : Nat} (e : runFuel out.prog h k vm = .halt .ok v) :
    ∃ m c A L D l, Began vm.mem m c A L D l ∧ ∃ op, op ∈ vaultAt.map (·.1) ∧ (at_ tagAt).val m = some (.ofNat op) ∧
      ∀ i, (op, i) ∈ onVault → ∀ {P : Port} {rent now : Nat}, Tells S now → Held P rent m (A i) → Kept' P.v → asks P m c A D l →
        ∃ P' ps, (P' = P ∨ Acts H Q N vault now P ps P') ∧ Held P' rent v.mem (A i) := by
  obtain ⟨n, m, c, A, L, D, l, B, x, hx, t, m', r, fin⟩ := vault_began b hS V F e
  refine ⟨m, c, A, L, D, l, B, x.1, by rw [the_table_is_whole]; exact List.mem_map_of_mem hx, t, fun i hi P rent now clk hV k q => ?_⟩
  cases n with
  | zero => cases r
  | succ n =>
    obtain ⟨⟨P', ps, a, held⟩, kept⟩ := all x.1 i x.2 hi hx B r clk hV k q
    have t' := t
    rw [at_val] at t'
    rw [fin (by rw [at_val]; exact kept _ t')]
    exact ⟨P', ps, a, held⟩

/-! ## Those that are proved -/

theorem freeze_refines (T : Tidy' S) (asks : Asks) : Refines H Q N vault S asks 0 Life.freeze := fun B r _ _ now clk hV _ _ => by
  obtain ⟨-, t, told, acts, held, -, kept⟩ := Life.freeze_acts (H := H) (Q := Q) (N := N) (vault := vault) T B r hV
  obtain rfl := clk t told
  exact ⟨⟨_, _, .inr acts, held⟩, kept⟩

/-- The instructions whose `Refines` is a theorem of this file. One that is added leaves `owed`. -/
def shown : List Nat := [Life.opFreeze]
/-- **What is still a premise of `whatever_anybody_sends`**, and all of it. -/
def owed : List Nat := (onVault.map (·.1)).filter fun op => !shown.contains op
example : owed = [Life.opDeposit, Settle.opSettle, Life.opClaim, Life.opHandOff, Settle.opFlows, Settle.opCheckSettle, Life.opReclaim, Life.opEscape, Life.opDepositClose, Life.opPost, OrderFill.opFill,
  OrderFill.opExpire, SealedQueue.opSeal, SealedQueue.opResolve, Crossing.opTake, Crossing.opSeal, Crossing.opLand, Crossing.opEscape, Crossing.opReclaim] := by decide

/-! ## A life -/

/-- What `Held` reads of an account: its fields, and its lamports. -/
theorem Held.elsewhere {P : Port} {rent more : Nat} {g g₂ : GuestMem} {a a₂ : Nat} (h : Held P rent g a)
    (data : ∀ w o, aData ≤ o → g₂.load w (.ofNat (a₂ + o)) = g.load w (.ofNat (a + o))) (lam : ∀ x, wd g (a + aLamports) = some x → ∃ y, wd g₂ (a₂ + aLamports) = some y ∧ y.toNat = x.toNat + more) :
    Held P (rent + more) g₂ a₂ := by
  have same : ∀ o, dw g₂ a₂ o = dw g a o := fun o => data .b8 (aData + o) (Nat.le_add_right _ _)
  obtain ⟨x, h1, h2⟩ := h.lamports
  obtain ⟨y, h3, h4⟩ := lam x h1
  exact { frozen := (data .b1 _ (Nat.le_add_right _ _)).trans h.frozen
          made := by rw [same]; exact h.made
          sum := by rw [same]; exact h.sum
          inbox := by rw [same]; exact h.inbox
          taken := by rw [same]; exact h.taken
          exited := by rw [same]; exact h.exited
          reclaimed := by rw [same]; exact h.reclaimed
          escaped := by rw [same]; exact h.escaped
          settled := by rw [same]; exact h.settled
          lease := by rw [same]; exact h.lease
          wind := by rw [same]; exact h.wind
          window := by rw [same]; exact h.window
          gap := by rw [same]; exact h.gap
          next := by rw [same]; exact h.next
          root := by obtain ⟨x, r, e⟩ := h.root; exact ⟨x, fun i hi => (same _).trans (r i hi), e⟩
          lamports := ⟨y, h3, by omega⟩ }

variable (H Q N vault S)

/-- **The life of a vault's account**: in the memory `g`, at the address `a`, with the slot of the last instruction. Each run of the file is on a memory of its own, in which the runtime lays the account out as
the one before left it. -/
inductive Lives (asks : Asks) (out : Assembled) (h : SyscallHandler) : Nat → GuestMem → Nat → Prop where
  /-- `OPEN` made it: a port with nothing in it. -/
  | opened {g : GuestMem} {a rent : Nat} (root : Dg) (now lease wind window gap : Nat) (is : Held ⟨⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0⟩, [], window, gap⟩ rent g a) :
      Lives asks out h now g a
  /-- A transaction ran the file, with success. The instruction that it was has a vault, at `a'`: there the runtime laid the account out as it was, and the others are what the instruction asks. -/
  | ran {clock now k : Nat} {g : GuestMem} {vm v : VmState} {a a' : Nat} (was : Lives asks out h clock g a) (on : clock ≤ now) (clk : Tells S now)
      (V : Entry vm) (F : Flat vm.mem) (run : runFuel out.prog h k vm = .halt .ok v)
      (accounts_ : ∀ {m : GuestMem} {c D l op : Nat} {A L : Nat → Nat}, Began vm.mem m c A L D l → (at_ tagAt).val m = some (.ofNat op) → ∃ i, (op, i) ∈ onVault ∧ A i = a' ∧
        ∀ {P : Port} {rent : Nat}, Held P rent g a → Held P rent m a' ∧ (Kept' P.v → asks P m c A D l)) : Lives asks out h now v.mem a'
  /-- Anything else that happened on Solana: the account's data is what it was, and it has no less. -/
  | other {clock now more : Nat} {g g₂ : GuestMem} {a a₂ : Nat} (was : Lives asks out h clock g a) (on : clock ≤ now)
      (data : ∀ w o, aData ≤ o → g₂.load w (.ofNat (a₂ + o)) = g.load w (.ofNat (a + o)))
      (lam : ∀ x, wd g (a + aLamports) = some x → ∃ y, wd g₂ (a₂ + aLamports) = some y ∧ y.toNat = x.toNat + more) : Lives asks out h now g₂ a₂

variable {H Q N vault S}

/-- **Whatever anybody sends, the vault is the model's.** At each moment of its life the account is a port that some instructions of the model led to, one after another in the slots that the runtime
told, the last of them no later than this. -/
theorem whatever_anybody_sends {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {clock : Nat} {g : GuestMem} {a : Nat} (life : Lives S asks out h clock g a) :
    ∃ P rent slot, slot ≤ clock ∧ Since H Q N vault slot P ∧ Held P rent g a := by
  induction life with
  | opened root now lease wind window gap is => exact ⟨_, _, now, Nat.le_refl _, .opened root now lease wind window gap, is⟩
  | @ran clock now k g vm v a a' _ on clk V F run accounts_ ih =>
    obtain ⟨P, rent, slot, le, since, held⟩ := ih
    have k' := reached_kept (port_reached since)
    obtain ⟨m, c, A, L, D, l, B, op, -, tag, r⟩ := any_run_is_the_models all b hS V F run
    obtain ⟨i, is, rfl, laid⟩ := accounts_ B tag
    obtain ⟨held, met⟩ := laid held
    obtain ⟨P', ps, step, held'⟩ := r i is clk held k' (met k')
    rcases step with rfl | act
    · exact ⟨P', _, slot, Nat.le_trans le on, since, held'⟩
    · exact ⟨P', _, now, Nat.le_refl _, .then_ now (Nat.le_trans le on) since act, held'⟩
  | @other clock now more g g₂ a a₂ _ on data lam ih =>
    obtain ⟨P, rent, slot, le, since, held⟩ := ih
    exact ⟨P, rent + more, slot, Nat.le_trans le on, since, held.elsewhere data lam⟩

/-- So it can pay whom it owes, pays nobody twice, and an entry is taken or returned by a slot that its sender can compute (`taken_or_returned`). -/
theorem and_so_it_is_solvent {asks : Asks} (all : ∀ op i s, (op, i) ∈ onVault → (op, s) ∈ handlers → Refines H Q N vault S asks i s) {out : Assembled} (b : build = .ok out) {h : SyscallHandler}
    (hS : Answers h S) {clock : Nat} {g : GuestMem} {a : Nat} (life : Lives S asks out h clock g a) : ∃ P rent, Held P rent g a ∧
      P.v.lamports = still P.v.untaken P.v.inbox P.v.reclaimed + still P.v.exits 0 P.v.claimed + (P.v.taken - amt P.v.exits - P.v.left) ∧ P.v.claimed.Nodup ∧ P.v.reclaimed.Nodup := by
  obtain ⟨P, rent, _, _, since, held⟩ := whatever_anybody_sends all b hS life
  exact ⟨P, rent, held, (port_solvent since).1, (port_once since).1, (port_once since).2.1⟩

#assert_std_axioms freeze_refines the_table_is_whole any_run_is_the_models whatever_anybody_sends and_so_it_is_solvent

end
end SolanaLift.Vault
