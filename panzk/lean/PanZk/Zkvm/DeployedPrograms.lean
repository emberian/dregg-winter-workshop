-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# A program that was deployed on a ledger stays as it is

A Solana program that somebody deploys while a ledger runs is an account there: under one key, the same for all of them, with the program's name as its commitment, at an address that is made of the two
(`Config.home`), or at one that was made before the program was built. A run of the program is proved against the state that its batch began with, where the proof opens that account. This file is why that
is enough for every message of the batch, and why nobody can replace a program.

* `a_program_stays`: after any actions the account is there with the same key and the same name, or one of these very actions has a leg of this account, or a change of its key, that the backend took under
  that key (`Shown`).
* `opened_once`: so what the first state says of a program is what every later one of the batch says.
* `a_deployment_names_it`, `a_reserved_address_is_named`: the two ways in which a program gets its account leave it with its name.

The second case of `a_program_stays` is stated and not assumed away: it has the leg or the change with the proof that was taken. The key is the digest of a text (`dsig_solana_wire::deployed::vk`), so whoever
has such a proof has a key or a circuit whose digest is that of the text.

This is of the kernel (`apply`). That a batch of the step book is one of the kernel is `SolanaSquaredBook/Refine`.
-/

namespace PanZk.Zkvm.SolanaSquared.DeployedPrograms

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

variable {P : Type} {cfg : Config} {be : Backend P}

/-- The account at `at_` is under the key `vk`, has no floor and has the commitment `name`. What it holds and its count are open. -/
def Named (l : Ledger) (at_ : Key) (vk name : Digest) : Prop := ∃ v : VkAccount, get at_ l = some (.vk v) ∧ v.vk = vk ∧ v.floor = none ∧ v.commitment = name

/-- The action has a leg of the account at `at_`, or a change of its key, whose proof the backend took under the key `vk`. -/
inductive Shown (be : Backend P) (at_ : Key) (vk : Digest) : Action P → Prop where
  | leg (e : Exec P) (g : Leg P) (st : LegStatement) (has : g ∈ e.legs) (of : g.key = at_) (about : st.key = at_) (took : be.leg vk st g.proof = true) : Shown be at_ vk (.exec e)
  | change (next tx : Digest) (n skip : Nat) (auth p : P) (took : be.handover vk tx at_ n next auth = true) : Shown be at_ vk (.upgrade at_ next skip auth p)

/-- An address has one account. -/
theorem one_name_an_address {l : Ledger} {at_ : Key} {vk vk' name name' : Digest} (h : Named l at_ vk name) (h' : Named l at_ vk' name') : vk = vk' ∧ name = name' := by
  obtain ⟨v, e, rfl, _, rfl⟩ := h
  obtain ⟨v', e', rfl, _, rfl⟩ := h'
  cases e.symm.trans e'
  exact ⟨rfl, rfl⟩

theorem Named.put_other {l : Ledger} {at_ k : Key} {vk name : Digest} {a : Account} (h : Named l at_ vk name) (ne : k ≠ at_) : Named (put k a l) at_ vk name := by
  obtain ⟨v, e, rest⟩ := h
  exact ⟨v, by rw [get_put, ite_eq_right ne]; exact e, rest⟩

theorem write_keeps {l l' : Ledger} {k at_ : Key} {vk name : Digest} {a : Account} {x : Balances} (h : write cfg l k a = some (l', x)) (n : Named l at_ vk name) : Named l' at_ vk name := by
  unfold write at h
  split at h
  · rename_i c
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    refine n.put_other fun e => ?_
    subst e
    obtain ⟨v, g, _⟩ := n
    rw [g] at c
    simp [isVk] at c
  · cases h

theorem writeAll_keeps {at_ : Key} {vk name : Digest} : ∀ (ws : List (Key × Account)) {l l' : Ledger} {x : Balances},
    writeAll cfg l ws = some (l', x) → Named l at_ vk name → Named l' at_ vk name
  | [], l, l', x, h, n => by
    simp only [writeAll, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ n
  | (k, a) :: ws, l, l', x, h, n => by
    simp only [writeAll] at h
    split at h
    · cases h
    · rename_i l₁ y e
      split at h
      · cases h
      · rename_i l₂ z e'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ writeAll_keeps ws e' (write_keeps e n)

/-- A leg of the account at `at_` that the backend took under `vk`, among `gs`. -/
def LegOf (be : Backend P) (at_ : Key) (vk : Digest) (gs : List (Leg P)) : Prop := ∃ g ∈ gs, ∃ st : LegStatement, g.key = at_ ∧ st.key = at_ ∧ be.leg vk st g.proof = true

theorem leg_keeps {tx : Digest} {slot : Nat} {l l' : Ledger} {g : Leg P} {at_ : Key} {vk name : Digest} (h : legCfg cfg be tx slot l g = some l') (n : Named l at_ vk name) :
    Named l' at_ vk name ∨ LegOf be at_ vk [g] := by
  unfold legCfg at h
  split at h
  · rename_i v e
    split at h
    · rename_i c
      simp only [Option.some.injEq] at h
      subst h
      by_cases k : g.key = at_
      · obtain ⟨w, e', rfl, _⟩ := n
        rw [k, e'] at e
        cases e
        simp only [Bool.and_eq_true] at c
        exact .inr ⟨g, List.mem_cons_self, _, k, k, c.1.1⟩
      · exact .inl (n.put_other k)
    · cases h
  · cases h

theorem legAll_keeps {tx : Digest} {slot : Nat} {at_ : Key} {vk name : Digest} : ∀ (gs : List (Leg P)) {l l' : Ledger},
    legAllCfg cfg be tx slot l gs = some l' → Named l at_ vk name → Named l' at_ vk name ∨ LegOf be at_ vk gs
  | [], l, l', h, n => by
    simp only [legAllCfg, Option.some.injEq] at h
    exact .inl (h ▸ n)
  | g :: gs, l, l', h, n => by
    simp only [legAllCfg] at h
    split at h
    · cases h
    · rename_i l₁ e
      rcases leg_keeps e n with n₁ | ⟨g', m, r⟩
      · rcases legAll_keeps gs h n₁ with n₂ | ⟨g', m, r⟩
        · exact .inl n₂
        · exact .inr ⟨g', List.mem_cons_of_mem _ m, r⟩
      · exact .inr ⟨g', List.mem_singleton.1 m ▸ List.mem_cons_self, r⟩

theorem clear_keeps {s s' : L2State} {e : Exec P} {at_ : Key} {vk name : Digest} (h : clear cfg be s e = some s') (n : Named s.accounts at_ vk name) :
    Named s'.accounts at_ vk name ∨ LegOf be at_ vk e.legs := by
  unfold clear at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i l x w
  split at h
  · cases h
  rename_i l' g
  dsimp only at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact legAll_keeps e.legs g (writeAll_keeps e.writes w n)
  · cases h

theorem creditTo_keeps {a : Asset} {k : Nat} {v : VkAccount} {w : Account} (h : creditTo a k (.vk v) = some w) : ∃ v', w = .vk v' ∧ v'.vk = v.vk ∧ v'.floor = v.floor ∧ v'.commitment = v.commitment := by
  simp only [creditTo, Option.some.injEq] at h
  exact ⟨_, h.symm, rfl, rfl, rfl⟩

theorem credited_keeps {l : Ledger} {d : Deposit} {w : Account} {vk name : Digest} (h : credited cfg l d = some w) (n : Named l d.to vk name) :
    ∃ v, w = .vk v ∧ v.vk = vk ∧ v.floor = none ∧ v.commitment = name := by
  obtain ⟨v, e, rfl, f, rfl⟩ := n
  unfold credited at h
  split at h
  · cases h
  split at h
  · unfold arrived at h
    rw [e] at h
    cases h
  · rw [e] at h
    dsimp only at h
    split at h
    · obtain ⟨w, r, a, b, c⟩ := creditTo_keeps h
      exact ⟨w, r, a, b.trans f, c⟩
    · cases h

/-- One action. -/
theorem apply_keeps {s s' : L2State} {act : Action P} {at_ : Key} {vk name : Digest} (h : apply cfg be s act = some s') (n : Named s.accounts at_ vk name) :
    Named s'.accounts at_ vk name ∨ Shown be at_ vk act := by
  cases act with
  | exec e =>
    simp only [apply, exec] at h
    split at h
    · rcases clear_keeps h n with n' | ⟨g, m, st, k, a, t⟩
      · exact .inl n'
      · exact .inr (.leg e g st m k a t)
    · cases h
  | register x =>
    simp only [apply, Option.some.injEq] at h
    exact .inl (h ▸ n)
  | create x floor c k p =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i port w
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine .inl (n.put_other fun e => ?_)
      obtain ⟨v, g, _⟩ := n
      rw [e, g] at w
      exact waiting_no_key w
    · cases h
  | upgrade k x skip auth p =>
    simp only [apply] at h
    split at h
    · rename_i v e
      unfold rekey at h
      split at h
      · rename_i c
        simp only [Option.some.injEq] at h
        subst h
        by_cases q : k = at_
        · subst q
          obtain ⟨w, e', rfl, _⟩ := n
          rw [e'] at e
          cases e
          simp only [Bool.and_eq_true] at c
          exact .inr (.change x _ _ skip auth p c.1.1.2)
        · exact .inl (n.put_other q)
      · cases h
    · cases h
  | deposit =>
    simp only [apply] at h
    split at h
    · cases h
    rename_i d _
    split at h
    · cases h
    rename_i w t
    simp only [Option.some.injEq] at h
    subst h
    by_cases q : d.to = at_
    · subst q
      obtain ⟨v, rfl, r⟩ := credited_keeps (taken_some t) n
      exact .inl ⟨v, by rw [get_put, ite_eq_left rfl], r⟩
    · exact .inl (n.put_other q)
  | refund d =>
    simp only [apply] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact .inl (h ▸ n)
    · cases h
  | tick =>
    simp only [apply, Option.some.injEq] at h
    exact .inl (h ▸ n)
  | draw k =>
    simp only [apply] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact .inl (h ▸ n)
    · cases h

/-- **A program stays as it is**: after any actions it is at its address with its name, or one of these actions has a leg of it or a change of its key that the backend took under the key of programs. -/
theorem a_program_stays {at_ : Key} {vk name : Digest} : ∀ (acts : List (Action P)) {s s' : L2State},
    applyAll cfg be s acts = some s' → Named s.accounts at_ vk name → Named s'.accounts at_ vk name ∨ ∃ a ∈ acts, Shown be at_ vk a
  | [], s, s', h, n => by
    simp only [applyAll, Option.some.injEq] at h
    exact .inl (h ▸ n)
  | a :: acts, s, s', h, n => by
    simp only [applyAll] at h
    split at h
    · cases h
    · rename_i s₁ e
      rcases apply_keeps e n with n₁ | m
      · rcases a_program_stays acts h n₁ with n₂ | ⟨b, i, t⟩
        · exact .inl n₂
        · exact .inr ⟨b, List.mem_cons_of_mem _ i, t⟩
      · exact .inr ⟨a, List.mem_cons_self, m⟩

/-- **What the state that a batch begins with says of a program is so at each of its messages**: `first` are the actions before one, and what is at the address then has the name that was opened. -/
theorem opened_once {at_ : Key} {vk name other : Digest} {first : List (Action P)} {s s' : L2State} (h : applyAll cfg be s first = some s') (n : Named s.accounts at_ vk name)
    (then_ : Named s'.accounts at_ vk other) : other = name ∨ ∃ a ∈ first, Shown be at_ vk a :=
  (a_program_stays first h n).imp (fun n' => (one_name_an_address then_ n').2) id

/-- A deployment leaves the name at the address that is made of it. -/
theorem a_deployment_names_it {s s' : L2State} {vk name : Digest} {k : Nat} {p : P} (h : apply cfg be s (.create vk none name k p) = some s') :
    Named s'.accounts (cfg.home vk none name k) vk name := by
  simp only [apply] at h
  split at h
  · cases h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨_, by rw [get_put, ite_eq_left rfl], rfl, rfl, rfl⟩
  · cases h

/-- Of an address that was made before its program: when the account has the name, the change of its key to that of programs makes it the program's. -/
theorem a_reserved_address_is_named {s s' : L2State} {at_ : Key} {vk own name : Digest} {skip : Nat} {auth p : P} (n : Named s.accounts at_ own name)
    (h : apply cfg be s (.upgrade at_ vk skip auth p) = some s') : Named s'.accounts at_ vk name := by
  obtain ⟨v, e, _, f, c⟩ := n
  simp only [apply, e] at h
  unfold rekey at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨⟨vk, v.floor, v.commitment, v.port, firstOfNext (v.nonce + skip)⟩, by rw [get_put, ite_eq_left rfl], rfl, f, c⟩
  · cases h

/-! ## The other case happens where it is let -/

section Example

private def cfg₀ : Config := { bridged := fun _ => false, assetOf := fun _ => 0, deposits := [], empty := 0, names := fun _ => some [], handoverTx := fun _ _ _ => 1, home := fun _ _ _ _ => 5 }
private def shut : Backend Unit := { builtin := fun _ _ => false, bytecode := fun _ _ => false, leg := fun _ _ _ => false, handover := fun _ _ _ _ _ _ => false, floor := fun _ _ _ => false }
private def open_ : Backend Unit := { shut with handover := fun _ _ _ _ _ _ => true }
private def start : L2State := { accounts := [], registry := [7, 8], vault := [], fees := 0, inbox := 0, done := [], bondPool := 0, slot := 0 }

/-- With a verifier that takes a change of key under the programs' key, a program has another key after it. With one that takes none, the same action is refused. -/
#tooth tooth_a_key_that_agrees :
    ((applyAll cfg₀ open_ start [.create 7 none 3 0 (), .upgrade 5 8 0 () ()]).map fun s => (get 5 s.accounts).map fun | .vk v => v.vk | _ => 0) = some (some 8) ∧
      applyAll cfg₀ shut start [.create 7 none 3 0 (), .upgrade 5 8 0 () ()] = none ∧ (applyAll cfg₀ shut start [.create 7 none 3 0 ()]).isSome = true := by decide

end Example

#assert_std_axioms a_program_stays opened_once a_deployment_names_it a_reserved_address_is_named

end PanZk.Zkvm.SolanaSquared.DeployedPrograms
